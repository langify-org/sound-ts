import type { Refined } from "sound-ts";

export type OrderState = "draft" | "paid" | "shipped" | "cancelled";
export type OrderEvent = "pay" | "ship" | "cancel";

export type TransitionResult =
  | { readonly kind: "ok"; readonly next: OrderState }
  | { readonly kind: "err"; readonly from: OrderState };

const canShipEns = (state: OrderState, res: boolean): boolean => res === (state === "paid");

export const canShip: Refined<(state: OrderState) => boolean, typeof canShipEns> = (state) =>
  state === "paid";

const transitionEns = (
  state: OrderState,
  event: OrderEvent,
  res: TransitionResult,
): boolean => {
  if (state === "draft" && event === "pay") {
    return res.kind === "ok" && res.next === "paid";
  }
  if (state === "draft" && event === "cancel") {
    return res.kind === "ok" && res.next === "cancelled";
  }
  if (state === "paid" && event === "ship") {
    return res.kind === "ok" && res.next === "shipped";
  }
  if (state === "paid" && event === "cancel") {
    return res.kind === "ok" && res.next === "cancelled";
  }
  return res.kind === "err" && res.from === state;
};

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
