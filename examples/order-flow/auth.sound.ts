import { Brand, Secret, Shape, contract, type Infer } from "sound-ts";
import {
  addMoney,
  debitMoney,
  getCents,
  getCurrency,
  isSupportedCurrency,
  parseMoney,
  type Money,
  type MoneyResult,
} from "./money.sound.ts";

export const ApprovedPayment = Brand(
  "ApprovedPayment",
  Shape.record({ orderId: Shape.str, paidCents: Shape.big, currency: Shape.str }),
);
export type ApprovedPayment = Infer<typeof ApprovedPayment>;

export const PaymentApiKey = Secret("PaymentApiKey", Shape.str);
export type PaymentApiKey = Infer<typeof PaymentApiKey>;

export type PaymentDecision =
  | {
      readonly kind: "approved";
      readonly receipt: ApprovedPayment;
      readonly remaining: Money;
      readonly key: PaymentApiKey;
    }
  | { readonly kind: "rejected"; readonly reason: string };

export const approvePayment = contract(
  {
    ensures: (orderId, balance, price, _apiKey, res) => {
      if (
        orderId !== "" &&
        getCurrency(balance) === getCurrency(price) &&
        getCents(price) > 0n &&
        getCents(balance) >= getCents(price)
      ) {
        if (res.kind !== "approved") {
          return false;
        }
        return (
          res.receipt.orderId === orderId &&
          res.receipt.paidCents === getCents(price) &&
          res.receipt.currency === getCurrency(price) &&
          getCents(res.remaining) + getCents(price) === getCents(balance)
        );
      }
      return res.kind === "rejected" && res.reason !== "";
    },
  },
  (orderId: string, balance: Money, price: Money, apiKey: PaymentApiKey): PaymentDecision => {
    if (orderId === "") {
      return { kind: "rejected", reason: "empty orderId" };
    }
    if (getCurrency(balance) !== getCurrency(price)) {
      return { kind: "rejected", reason: "currency mismatch" };
    }
    if (getCents(price) <= 0n) {
      return { kind: "rejected", reason: "price must be positive" };
    }
    if (getCents(balance) < getCents(price)) {
      return { kind: "rejected", reason: "insufficient funds" };
    }
    const remaining = debitMoney(balance, price);
    const receipt = ApprovedPayment.wrap({
      orderId,
      paidCents: getCents(price),
      currency: getCurrency(price),
    });
    return { kind: "approved", receipt, remaining, key: apiKey };
  },
);

export const refundPayment = contract(
  {
    ensures: (balance, receipt, res) => {
      if (
        getCurrency(balance) === receipt.currency &&
        getCents(balance) >= 0n &&
        receipt.paidCents > 0n &&
        isSupportedCurrency(receipt.currency)
      ) {
        if (res.kind !== "ok") {
          return false;
        }
        return (
          getCurrency(res.value) === receipt.currency &&
          getCents(res.value) === getCents(balance) + receipt.paidCents
        );
      }
      return res.kind === "err" && res.reason !== "";
    },
  },
  (balance: Money, receipt: ApprovedPayment): MoneyResult => {
    if (getCurrency(balance) !== receipt.currency) {
      return { kind: "err", reason: "currency mismatch" };
    }
    if (getCents(balance) < 0n || receipt.paidCents <= 0n) {
      return { kind: "err", reason: "invalid amount" };
    }
    const refundRes = parseMoney(receipt.paidCents, receipt.currency);
    if (refundRes.kind === "err") {
      return { kind: "err", reason: refundRes.reason };
    }
    return { kind: "ok", value: addMoney(balance, refundRes.value) };
  },
);
