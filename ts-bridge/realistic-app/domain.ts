import {
  type Brand,
  type Option,
  type Result,
  brandUnwrap,
  defineSchema,
  schemaDecode,
} from "../src/runtime.ts";

export type OrderId = Brand<"OrderId", string>;
export type PositiveCents = Brand<"PositiveCents", number>;

export const OrderIdSchema = defineSchema("OrderId", (s: string) => s.length > 0);
export const PositiveCentsSchema = defineSchema("PositiveCents", (n: number) => n > 0);

export type LineItem = {
  readonly sku: string;
  readonly unitCents: number;
  readonly qty: number;
  readonly couponOffCents?: number;
};

export type LinePricingView = {
  readonly unitCents: number;
  readonly qty: number;
};

export type OrderStatus =
  | { readonly tag: "paid"; readonly value: number }
  | { readonly tag: "refunded"; readonly value: string }
  | { readonly tag: "pending"; readonly value: number };

export function parseOrderId(raw: string): Result<OrderId, string> {
  return schemaDecode(OrderIdSchema, raw);
}

export function parsePositiveCents(raw: number): Result<PositiveCents, string> {
  return schemaDecode(PositiveCentsSchema, raw);
}

export function extractCents(p: PositiveCents): number {
  return brandUnwrap(p);
}

export function effectiveCoupon(item: LineItem): Option<number> {
  return item.couponOffCents;
}
