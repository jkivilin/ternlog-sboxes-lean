import TernlogSboxes.CanonMin

/-!
# Every canonical form of appendix C is the smallest member of its class

`canonCheck` over all rows is evaluated by `native_decide` (trusted via
`Lean.ofReduceBool`); `canon_smallest` is kernel-checked.
-/

namespace Ternlog.Classes

theorem canon_checks : (rows.all fun r => canonCheck r.canon) = true := by native_decide

/-- Each listed canonical form is lexicographically at most every member
`B·K(A·x ⊕ a) ⊕ b` of its class. -/
theorem canons_smallest : ∀ r ∈ rows, ∀ (Tb : Sbox) A a B b, AffineEquiv Tb r.canon A a B b →
    lexLE (first16 r.canon) (first16 Tb) = true :=
  fun r hr => canon_smallest r.canon (List.all_eq_true.mp canon_checks r hr)

end Ternlog.Classes
