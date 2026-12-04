import { Opaque, Shape, type Infer, type InferShape, type Refined } from "sound-ts";

export const CurrencyShape = Shape.enum(["USD", "EUR", "JPY"]);
export type Currency = InferShape<typeof CurrencyShape>;

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

export const Money = Opaque(
  "Money",
  Shape.record({ cents: Shape.big, currency: CurrencyShape }),
);
const isMoney = (m: Infer<typeof Money>): boolean => Money.unwrap(m).cents >= 0n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

export type MoneyResult =
  | { readonly kind: "ok"; readonly value: Money }
  | { readonly kind: "err"; readonly reason: string };

export function mkMoney(cents: NonNeg, currency: Currency): Money {
  return Money.wrap({ cents, currency });
}

const sameCurrency = (a: Money, b: Money): boolean =>
  Money.unwrap(a).currency === Money.unwrap(b).currency;

export const addMoney: Refined<(a: Money, b: Money) => Money, undefined, typeof sameCurrency> = (
  a,
  b,
) =>
  Money.wrap({
    cents: Money.unwrap(a).cents + Money.unwrap(b).cents,
    currency: Money.unwrap(a).currency,
  });

const canDebit = (balance: Money, amount: Money): boolean =>
  Money.unwrap(balance).currency === Money.unwrap(amount).currency &&
  Money.unwrap(balance).cents >= Money.unwrap(amount).cents;

const debitMoneyEns = (balance: Money, amount: Money, after: Money): boolean =>
  Money.unwrap(after).currency === Money.unwrap(balance).currency &&
  Money.unwrap(after).cents + Money.unwrap(amount).cents === Money.unwrap(balance).cents;

export const debitMoney: Refined<
  (balance: Money, amount: Money) => Money,
  typeof debitMoneyEns,
  typeof canDebit
> = (balance, amount) =>
  Money.wrap({
    cents: Money.unwrap(balance).cents - Money.unwrap(amount).cents,
    currency: Money.unwrap(balance).currency,
  });

export function getCents(m: Money): NonNeg {
  return Money.unwrap(m).cents;
}

export function getCurrency(m: Money): Currency {
  return Money.unwrap(m).currency;
}

export function formatCents(m: Money): string {
  const u = Money.unwrap(m);
  return u.cents === 0n ? u.currency + ":zero" : u.currency + ":positive";
}
