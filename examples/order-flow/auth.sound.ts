import { Brand, Secret, Shape, type Infer, type Refined } from "sound-ts";
import {
  CurrencyShape,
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
  Shape.record({ orderId: Shape.str, paidCents: Shape.big, currency: CurrencyShape }),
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
  _orderId: string,
  balance: Money,
  price: Money,
  _apiKey: PaymentApiKey,
  res: PaymentDecision,
): boolean =>
  res.kind === "rejected" ||
  (res.receipt.paidCents === getCents(price) &&
    getCents(res.remaining) + res.receipt.paidCents === getCents(balance));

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

const refundPaymentEns = (balance: Money, receipt: ApprovedPayment, res: MoneyResult): boolean =>
  res.kind === "err" || getCents(res.value) === getCents(balance) + receipt.paidCents;

export const refundPayment: Refined<
  (balance: Money, receipt: ApprovedPayment) => MoneyResult,
  typeof refundPaymentEns
> = (balance, receipt) => {
  if (getCurrency(balance) !== receipt.currency) {
    return { kind: "err", reason: "currency mismatch" };
  }
  return { kind: "ok", value: addMoney(balance, mkMoney(receipt.paidCents, receipt.currency)) };
};
