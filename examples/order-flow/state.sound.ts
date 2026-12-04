import { contract } from "sound-ts";

export type OrderState =
  | { readonly kind: "draft" }
  | { readonly kind: "paid" }
  | { readonly kind: "shipped" }
  | { readonly kind: "cancelled" };

export type OrderEvent =
  | { readonly kind: "pay" }
  | { readonly kind: "ship" }
  | { readonly kind: "cancel" };

export type TransitionResult =
  | { readonly kind: "ok"; readonly next: OrderState }
  | { readonly kind: "err"; readonly from: OrderState };

export const canShip = contract(
  {
    ensures: (state, res) => res === (state.kind === "paid"),
  },
  (state: OrderState): boolean => state.kind === "paid",
);

export const transition = contract(
  {
    ensures: (state, event, res) => {
      if (state.kind === "draft" && event.kind === "pay") {
        return res.kind === "ok" && res.next.kind === "paid";
      }
      if (state.kind === "draft" && event.kind === "cancel") {
        return res.kind === "ok" && res.next.kind === "cancelled";
      }
      if (state.kind === "paid" && event.kind === "ship") {
        return res.kind === "ok" && res.next.kind === "shipped";
      }
      if (state.kind === "paid" && event.kind === "cancel") {
        return res.kind === "ok" && res.next.kind === "cancelled";
      }
      return res.kind === "err" && res.from.kind === state.kind;
    },
  },
  (state: OrderState, event: OrderEvent): TransitionResult => {
    if (state.kind === "draft") {
      if (event.kind === "pay") {
        return { kind: "ok", next: { kind: "paid" } };
      }
      if (event.kind === "cancel") {
        return { kind: "ok", next: { kind: "cancelled" } };
      }
      return { kind: "err", from: state };
    }
    if (state.kind === "paid") {
      if (event.kind === "ship") {
        return { kind: "ok", next: { kind: "shipped" } };
      }
      if (event.kind === "cancel") {
        return { kind: "ok", next: { kind: "cancelled" } };
      }
      return { kind: "err", from: state };
    }
    return { kind: "err", from: state };
  },
);
