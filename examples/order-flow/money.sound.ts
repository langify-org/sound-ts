import { Opaque, Shape, contract, type Infer } from "sound-ts";

export const Money = Opaque("Money", Shape.record({ cents: Shape.big, currency: Shape.str }));
export type Money = Infer<typeof Money>;

export type MoneyResult =
  | { readonly kind: "ok"; readonly value: Money }
  | { readonly kind: "err"; readonly reason: string };

export function isSupportedCurrency(currency: string): boolean {
  return currency !== "";
}

export const parseMoney = contract(
  {
    ensures: (cents, currency, res) => {
      if (cents >= 0n && isSupportedCurrency(currency)) {
        return (
          res.kind === "ok" &&
          (Money.unwrap(res.value).cents === cents && Money.unwrap(res.value).currency === currency)
        );
      }
      return res.kind === "err" && res.reason !== "";
    },
  },
  (cents: bigint, currency: string): MoneyResult => {
    if (cents < 0n) {
      return { kind: "err", reason: "amount cannot be negative" };
    }
    if (!isSupportedCurrency(currency)) {
      return { kind: "err", reason: "currency cannot be empty" };
    }
    return { kind: "ok", value: Money.wrap({ cents, currency }) };
  },
);

export const addMoney = contract(
  {
    requires: (a, b) => {
      const ua = Money.unwrap(a);
      const ub = Money.unwrap(b);
      return ua.currency === ub.currency && ua.cents >= 0n && ub.cents >= 0n;
    },
    ensures: (a, b, res) => {
      const ua = Money.unwrap(a);
      const ub = Money.unwrap(b);
      const ur = Money.unwrap(res);
      return ur.currency === ua.currency && ur.cents === ua.cents + ub.cents;
    },
  },
  (a: Money, b: Money): Money => {
    const ua = Money.unwrap(a);
    const ub = Money.unwrap(b);
    return Money.wrap({ cents: ua.cents + ub.cents, currency: ua.currency });
  },
);

export const debitMoney = contract(
  {
    requires: (balance, amount) => {
      const b = Money.unwrap(balance);
      const a = Money.unwrap(amount);
      return b.currency === a.currency && b.cents >= 0n && a.cents >= 0n && b.cents >= a.cents;
    },
    ensures: (balance, amount, after) => {
      const b = Money.unwrap(balance);
      const a = Money.unwrap(amount);
      const r = Money.unwrap(after);
      return r.currency === b.currency && r.cents >= 0n && r.cents + a.cents === b.cents;
    },
  },
  (balance: Money, amount: Money): Money => {
    const b = Money.unwrap(balance);
    const a = Money.unwrap(amount);
    return Money.wrap({ cents: b.cents - a.cents, currency: b.currency });
  },
);

export function getCents(m: Money): bigint {
  return Money.unwrap(m).cents;
}

export function getCurrency(m: Money): string {
  return Money.unwrap(m).currency;
}

// Simplified tier label: SoundTS currently has no bigint->string conversion.
export function formatCents(m: Money): string {
  const u = Money.unwrap(m);
  if (u.cents === 0n) {
    return u.currency + ":zero";
  }
  if (u.cents > 0n) {
    return u.currency + ":positive";
  }
  return u.currency + ":negative";
}
