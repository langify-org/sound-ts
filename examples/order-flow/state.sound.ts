import { Shape, type InferShape, type Refined } from "sound-ts";

export const OrderStateShape = Shape.enum(["draft", "paid", "shipped", "cancelled"]);
export type OrderState = InferShape<typeof OrderStateShape>;

export const OrderEventShape = Shape.enum(["pay", "ship", "cancel"]);
export type OrderEvent = InferShape<typeof OrderEventShape>;

export type TransitionResult =
  | { readonly kind: "ok"; readonly next: OrderState }
  | { readonly kind: "err"; readonly from: OrderState };

export function canShip(state: OrderState): boolean {
  return state === "paid";
}

const transitionEns = (
  state: OrderState,
  event: OrderEvent,
  res: TransitionResult,
): boolean =>
  res.kind === "err"
    ? res.from === state
    : state !== "shipped" &&
      state !== "cancelled" &&
      !(state === "draft" && event === "ship");

export const transition: Refined<
  (state: OrderState, event: OrderEvent) => TransitionResult,
  typeof transitionEns
> = (state, event) => {
  if (state === "draft") {
    if (event === "pay") {
      return { kind: "ok", next: "paid" };
    }
    if (event === "cancel") {
      return { kind: "ok", next: "cancelled" };
    }
    return { kind: "err", from: state };
  }
  if (state === "paid") {
    if (event === "ship") {
      return { kind: "ok", next: "shipped" };
    }
    if (event === "cancel") {
      return { kind: "ok", next: "cancelled" };
    }
    return { kind: "err", from: state };
  }
  return { kind: "err", from: state };
};
