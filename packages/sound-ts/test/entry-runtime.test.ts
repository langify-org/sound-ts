import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { Sealed, Shape, boundary, type Infer } from "../src/runtime.ts";

const AdminUser = Sealed(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
  (u): boolean => u.role === "admin" && u.name !== "",
);
type AdminUser = Infer<typeof AdminUser>;

const AuthorizedTask = Sealed(
  "AuthorizedTask",
  Shape.record({ assignee: Shape.brand(AdminUser), title: Shape.str }),
  (t): boolean => t.assignee.role === "admin" && t.title !== "",
);
type AuthorizedTask = Infer<typeof AuthorizedTask>;

// Notice zero duplicate parameter type annotations — TypeScript infers (task: AuthorizedTask, prefix: string) from Shape tuple!
const runTask = boundary(
  [Shape.brand(AuthorizedTask), Shape.str],
  (task, prefix): string => `${prefix}:${task.assignee.name}:${task.title}`,
);

const echoTask = boundary(
  [Shape.brand(AuthorizedTask)],
  (task): AuthorizedTask => task,
);

const optBoundary = boundary(
  [Shape.opt(Shape.str), Shape.big],
  (label, count): { readonly label: string | undefined; readonly count: bigint } => ({
    label,
    count: count + 1n,
  }),
);

describe("SoundTS v0.1 Stateless Runtime Boundary & Shape Hardening", () => {
  it("accepts valid branded arguments and enforces contract via stateless re-validation", () => {
    const admin = AdminUser.trySeal({ role: "admin", name: "alice" });
    assert.ok(admin !== undefined);
    const task = AuthorizedTask.trySeal({ assignee: admin, title: "deploy" });
    assert.ok(task !== undefined);
    assert.equal(runTask(task, "RUN"), "RUN:alice:deploy");

    const optRes = optBoundary(undefined, 41n);
    assert.deepEqual(optRes, { label: undefined, count: 42n });
    assert.ok(Object.isFrozen(optRes));
  });

  it("defeats outer forgery via direct Brand.seal, fake duplicate Sealed, and `as any` casts", () => {
    // Attack 1: Outer unchecked JS/TS calls AdminUser.seal directly with a guest record
    const forgedAdmin = AdminUser.seal({ role: "guest", name: "mallory" });
    const forgedTask = AuthorizedTask.seal({ assignee: forgedAdmin, title: "pwn" });
    assert.throws(() => runTask(forgedTask, "RUN"), TypeError);

    // Attack 2: Outer creates a fake Sealed with the same tag name and permissive predicate
    const FakeAdmin = Sealed(
      "AdminUser",
      Shape.record({ role: Shape.str, name: Shape.str }),
      (): boolean => true,
    );
    const fakeAdminVal = FakeAdmin.trySeal({ role: "guest", name: "mallory" });
    assert.ok(fakeAdminVal !== undefined);
    assert.throws(
      () => runTask({ assignee: fakeAdminVal, title: "pwn" } as unknown as AuthorizedTask, "RUN"),
      TypeError,
    );

    // Attack 3: Raw untyped object / null / wrong arity / extra key
    assert.throws(
      () => runTask({ assignee: { role: "guest", name: "bob" }, title: "x" } as unknown as AuthorizedTask, "RUN"),
      TypeError,
    );
    assert.throws(() => (runTask as (...a: unknown[]) => unknown)(null, "RUN"), TypeError);
    assert.throws(() => (runTask as (...a: unknown[]) => unknown)(), TypeError);
    assert.throws(
      () =>
        runTask(
          { assignee: { role: "admin", name: "alice", extra: "bad" }, title: "x" } as unknown as AuthorizedTask,
          "RUN",
        ),
      TypeError,
    );
  });

  it("deep-clones and deep-freezes boundary return values (closes M4 mutable aliasing)", () => {
    // Even if inner function constructs a fresh mutable nested record, boundary deep-freezes it!
    const makeMutable = boundary([Shape.str], (name) => {
      const inner = { role: "admin", name };
      return Object.freeze({ assignee: inner, title: "shallow-outer" });
    });
    const returned = makeMutable("alice");
    assert.ok(Object.isFrozen(returned));
    assert.ok(Object.isFrozen(returned.assignee));
    assert.throws(() => {
      (returned.assignee as { role: string }).role = "guest";
    }, TypeError);

    // And echoTask returns a deep-frozen copy
    const admin = AdminUser.trySeal({ role: "admin", name: "alice" })!;
    const task = AuthorizedTask.trySeal({ assignee: admin, title: "deploy" })!;
    const out = echoTask(task);
    assert.ok(Object.isFrozen(out));
    assert.ok(Object.isFrozen(out.assignee));
  });

  it("hardens trySeal against lone surrogates, getters, Proxy traps, cycles, symbols, prototypes", () => {
    // Lone UTF-16 surrogate
    assert.equal(AdminUser.trySeal({ role: "admin", name: "\uD800" }), undefined);

    // Getter TOCTOU trap
    let calls = 0;
    const getterTrap = {
      get role(): string {
        calls += 1;
        return calls === 1 ? "admin" : "guest";
      },
      name: "alice",
    };
    assert.equal(AdminUser.trySeal(getterTrap), undefined);

    // Proxy returning different values on repeated get (defeated by data-descriptor check + clone-before-pred)
    let flip = false;
    const proxyTrap = new Proxy(
      { role: "admin", name: "alice" },
      {
        getOwnPropertyDescriptor(target, prop) {
          if (prop === "role") {
            flip = !flip;
            return { value: flip ? "admin" : "guest", enumerable: true, writable: true, configurable: true };
          }
          return Reflect.getOwnPropertyDescriptor(target, prop);
        },
      },
    );
    const sealedProxy = AdminUser.trySeal(proxyTrap);
    if (sealedProxy !== undefined) {
      // Because it was cloned & frozen before pred ran, repeated reads are invariant!
      assert.equal(sealedProxy.role, "admin");
      assert.equal(sealedProxy.role, "admin");
      assert.ok(Object.isFrozen(sealedProxy));
    }

    // Cyclic object
    const cyclic: Record<string, unknown> = { role: "admin" };
    cyclic["name"] = cyclic;
    assert.equal(AdminUser.trySeal(cyclic), undefined);

    // Hidden symbol property
    const withSym = { role: "admin", name: "alice", [Symbol("secret")]: 1 };
    assert.equal(AdminUser.trySeal(withSym), undefined);

    // Non-plain prototype
    class FakeUser {
      role = "admin";
      name = "alice";
    }
    assert.equal(AdminUser.trySeal(new FakeUser()), undefined);

    // Excess key and missing key
    assert.equal(AdminUser.trySeal({ role: "admin", name: "alice", extra: 1 }), undefined);
    assert.equal(AdminUser.trySeal({ role: "admin" }), undefined);

    // Shape construction guards
    assert.throws(() => Shape.opt(Shape.opt(Shape.str)), TypeError);
    assert.throws(() => Sealed("BadOpt", Shape.opt(Shape.str), () => true), TypeError);
    assert.throws(
      () => Shape.record(Object.defineProperty({}, "__proto__", { value: Shape.str, enumerable: true })),
      TypeError,
    );
  });

  it("enforces TypeScript nominal spread prevention at compile time", () => {
    const admin = AdminUser.trySeal({ role: "admin", name: "alice" });
    assert.ok(admin !== undefined);
    const acceptAdmin = (u: AdminUser): string => u.name;
    assert.equal(acceptAdmin(admin), "alice");

    const spreadObj = { ...admin };
    // @ts-expect-error Spread strips SealedNominalMarker and must NOT satisfy AdminUser
    const _forged1: AdminUser = spreadObj;
    // @ts-expect-error Raw structural object must NOT satisfy AdminUser
    const _forged2: AdminUser = { role: "admin", name: "alice" };
    void _forged1;
    void _forged2;
  });
});
