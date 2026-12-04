import { Brand, Secret, Shape, type Infer, type Refined } from "sound-ts";
import {
  addMoney,
  debitMoney,
  getCents,
  getCurrency,
  mkMoney,
  type Money,
  type MoneyResult,
} from "./money.sound.ts";

export const ApprovedPayment = Brand(
  "ApprovedPayment",
  Shape.record({
    orderId: Shape.str,
    paidCents: Shape.big,
    currency: Shape.enum(["USD", "EUR", "JPY"]),
  }),
);
const isApprovedPayment = (p: Infer<typeof ApprovedPayment>): boolean =>
  p.orderId !== "" && p.paidCents > 0n;
export type ApprovedPayment = Refined<Infer<typeof ApprovedPayment>, typeof isApprovedPayment>;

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

const approvePaymentEns = (
  orderId: string,
  balance: Money,
  price: Money,
  _apiKey: PaymentApiKey,
  res: PaymentDecision,
): boolean => {
  if (
    orderId !== "" &&
    getCurrency(balance) === getCurrency(price) &&
    getCents(price) > 0n &&
    getCents(balance) >= getCents(price)
  ) {
    return (
      res.kind === "approved" &&
      res.receipt.orderId === orderId &&
      res.receipt.paidCents === getCents(price) &&
      res.receipt.currency === getCurrency(price) &&
      getCents(res.remaining) + getCents(price) === getCents(balance)
    );
  }
  return res.kind === "rejected" && res.reason !== "";
};

export const approvePayment: Refined<
  (orderId: string, balance: Money, price: Money, apiKey: PaymentApiKey) => PaymentDecision,
  typeof approvePaymentEns
> = (orderId, balance, price, apiKey) => {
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
};

const refundPaymentEns = (balance: Money, receipt: ApprovedPayment, res: MoneyResult): boolean => {
  if (getCurrency(balance) === receipt.currency) {
    return (
      res.kind === "ok" &&
      getCurrency(res.value) === receipt.currency &&
      getCents(res.value) === getCents(balance) + receipt.paidCents
    );
  }
  return res.kind === "err" && res.reason !== "";
};

export const refundPayment: Refined<
  (balance: Money, receipt: ApprovedPayment) => MoneyResult,
  typeof refundPaymentEns
> = (balance, receipt) => {
  if (getCurrency(balance) !== receipt.currency) {
    return { kind: "err", reason: "currency mismatch" };
  }
  return { kind: "ok", value: addMoney(balance, mkMoney(receipt.paidCents, receipt.currency)) };
};
