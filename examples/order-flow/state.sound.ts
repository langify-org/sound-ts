import { Shape, type Data, type InferShape, type Refined } from "sound-ts";

export const OrderStateShape = Shape.enum(["draft", "paid", "shipped", "cancelled"]);
export type OrderState = InferShape<typeof OrderStateShape>;

export const OrderEventShape = Shape.enum(["pay", "ship", "cancel"]);
export type OrderEvent = InferShape<typeof OrderEventShape>;

export type TransitionResult = Data<
  | { kind: "ok"; next: OrderState }
  | { kind: "err"; from: OrderState }
>;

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
  switch (state) {
    case "draft":
      switch (event) {
        case "pay":
          return { kind: "ok", next: "paid" };
        case "cancel":
          return { kind: "ok", next: "cancelled" };
        case "ship":
          return { kind: "err", from: state };
      }
    case "paid":
      switch (event) {
        case "ship":
          return { kind: "ok", next: "shipped" };
        case "cancel":
          return { kind: "ok", next: "cancelled" };
        case "pay":
          return { kind: "err", from: state };
      }
    case "shipped":
    case "cancelled":
      return { kind: "err", from: state };
  }
};
