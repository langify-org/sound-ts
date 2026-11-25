// Passes `tsc --strict`, but rejected by SoundTs because `default:` silently swallows future ADT variants.
export type Status =
  | { readonly tag: "ok"; readonly value: number }
  | { readonly tag: "err"; readonly value: string };

export function badDefaultSwitch(st: Status): number {
  switch (st.tag) {
    case "ok":
      return st.value;
    default:
      return 0;
  }
}
