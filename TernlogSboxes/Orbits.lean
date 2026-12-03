import TernlogSboxes.CanonMin

/-!
# Affine maps and stabilisers, as computable data

Facts for the coverage proof in `coverage/` (which uses Mathlib for the
counting). Here everything is computed on tables: the 322560 affine maps
`x ↦ A·x ⊕ a`, a check that a table is affine, and for each class the number of
affine `f` for which `K ∘ f ∘ K⁻¹` is affine (the stabiliser of `K` under
`(f, g) ↦ g ∘ K ∘ f⁻¹`). The `native_decide` facts at the end are trusted via
`Lean.ofReduceBool`.
-/

namespace Ternlog.Classes

def affTbl (A : List Nat) (a : Nat) : List Nat := (List.range 16).map fun x => lin A x ^^^ a

/-- All `(A, a)` with `A` invertible and `a < 16`. -/
def affPairs : List (List Nat × Nat) := allA.flatMap fun A => (List.range 16).map (A, ·)

def affTbls : List (List Nat) := affPairs.map fun pa => affTbl pa.1 pa.2

/-- `h` equals `x ↦ lin cols x ⊕ h 0` on `0..15`, with `cols` read off at the unit
vectors. Evaluated lazily: it stops at the first position that differs. -/
def isAffF (h : Nat → Nat) : Bool :=
  let h0 := h 0
  let cols := [h 1 ^^^ h0, h 2 ^^^ h0, h 4 ^^^ h0, h 8 ^^^ h0]
  (List.range 16).all fun x => h x == lin cols x ^^^ h0

/-- `K⁻¹` as a table. -/
def invT (K : List Nat) : List Nat := (List.range 16).map fun y => K.idxOf y

/-- `K ∘ f ∘ K⁻¹` is affine, for `f x = lin A x ⊕ a` (`Ka`, `Ki`: `K`, `K⁻¹` as arrays). -/
def conjQ (Ka Ki : Array Nat) (A : List Nat) (a : Nat) : Bool :=
  isAffF fun y => Ka.getD (lin A (Ki.getD y 0) ^^^ a) 0

/-- Number of affine `f` with `K ∘ f ∘ K⁻¹` affine. -/
def stabCount (K : List Nat) : Nat :=
  let Ka := K.toArray
  let Ki := (invT K).toArray
  (affPairs.filter fun pa => conjQ Ka Ki pa.1 pa.2).length

/-- A table as a number, base 16. -/
def code (t : List Nat) : Nat := t.foldr (fun v acc => v + 16 * acc) 0

def stabCounts : List Nat := [1, 5, 4, 4, 12, 60, 5, 5, 1, 1, 1, 1, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 4, 4, 2, 2, 2, 2, 2, 1, 4, 8, 8, 1, 1, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 1, 1, 6, 18, 1, 3, 4, 3, 1, 1, 5, 2, 2, 2, 1, 1, 2, 6, 3, 1, 1, 2, 6, 3, 7, 2, 4, 8, 16, 8, 8, 8, 16, 32, 32, 16, 16, 448, 2, 4, 4, 2, 4, 3, 8, 8, 8, 8, 336, 6, 12, 12, 2, 4, 4, 6, 32, 16, 6, 48, 24, 32, 6, 8, 16, 8, 8, 336, 384, 192, 96, 64, 192, 64, 32, 288, 512, 384, 384, 2688, 3072, 322560]

theorem affTbls_length : affTbls.length = 322560 := by native_decide

/-- Each element is smaller than the next. -/
def incr : List Nat → Bool
  | a :: b :: l => decide (a < b) && incr (b :: l)
  | _ => true

theorem pairwise_of_incr : ∀ l : List Nat, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_incr (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem affTbls_codes_incr :
    incr ((affTbls.map code).mergeSort (fun a b => decide (a ≤ b))) = true := by native_decide

/-- The codes of the affine tables, sorted, increase strictly. -/
theorem affTbls_codes_sorted :
    ((affTbls.map code).mergeSort (fun a b => decide (a ≤ b))).Pairwise (· < ·) :=
  pairwise_of_incr _ affTbls_codes_incr

theorem stabCounts_eq : rows.map (fun r => stabCount r.canon) = stabCounts := by native_decide

end Ternlog.Classes
