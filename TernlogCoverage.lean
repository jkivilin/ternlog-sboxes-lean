import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import TernlogSboxes.Orbits
import TernlogSboxes.CanonAll
import TernlogSboxes.ClassSummary

/-!
# The 302 classes cover all 4-bit permutations

The group `AffSub × AffSub` of pairs of affine permutations of `0..15` acts on
permutations by `(f, g) • S = g ∘ S ∘ f⁻¹`; its orbits are the affine classes.

* `card_affSub`: there are 322560 affine permutations (a bijection with the
  enumerated tables of `Orbits.lean`, which are distinct).
* `card_stab`: the stabiliser of each canonical form has `stabCount` elements
  (a bijection with a filtered table list).
* By orbit–stabiliser the 302 orbits have `322560² / stabCount` elements, and
  these sum to 16!.
* Two canonical forms in one orbit would each be at most the other
  (`canons_smallest`), so the orbits are disjoint, and they fill all 16!
  permutations.

`coverage`: every permutation of `Fin 16` is `B·K(A·x ⊕ a) ⊕ b` for the
canonical form `K` of some row of appendix C.
-/

namespace Ternlog.Coverage
open Ternlog.Classes

/-! ## Affine maps on `0..15` -/

def Aff3 (f : Nat → Nat) : Prop :=
  ∀ x y z, x < 16 → y < 16 → z < 16 → f (x ^^^ y ^^^ z) = f x ^^^ f y ^^^ f z

def colsOf (f : Nat → Nat) : List Nat := [f 1 ^^^ f 0, f 2 ^^^ f 0, f 4 ^^^ f 0, f 8 ^^^ f 0]

private theorem split_bits : ∀ t : Fin 16,
    t.val = (t.val &&& 1) ^^^ (t.val &&& 2) ^^^ (t.val &&& 12) ∧
    t.val &&& 12 = (t.val &&& 4) ^^^ (t.val &&& 8) ^^^ 0 ∧
    (t.val &&& 1 = if t.val.testBit 0 then 1 else 0) ∧ (t.val &&& 2 = if t.val.testBit 1 then 2 else 0) ∧
    (t.val &&& 4 = if t.val.testBit 2 then 4 else 0) ∧ (t.val &&& 8 = if t.val.testBit 3 then 8 else 0) ∧
    t.val &&& 1 < 16 ∧ t.val &&& 2 < 16 ∧ t.val &&& 4 < 16 ∧ t.val &&& 8 < 16 ∧ t.val &&& 12 < 16 := by
  decide

private theorem xor_identity (x p0 p1 p2 p4 p8 : Nat) :
    ((if x.testBit 0 then p1 else p0) ^^^ (if x.testBit 1 then p2 else p0) ^^^
      ((if x.testBit 2 then p4 else p0) ^^^ (if x.testBit 3 then p8 else p0) ^^^ p0)) =
    lin [p1 ^^^ p0, p2 ^^^ p0, p4 ^^^ p0, p8 ^^^ p0] x ^^^ p0 := by
  unfold lin
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  apply Nat.eq_of_testBit_eq
  intro i
  cases x.testBit 0 <;> cases x.testBit 1 <;> cases x.testBit 2 <;> cases x.testBit 3 <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Nat.testBit_xor, Nat.zero_testBit] <;>
    cases p0.testBit i <;> cases p1.testBit i <;> cases p2.testBit i <;> cases p4.testBit i <;>
    cases p8.testBit i <;> rfl

theorem aff_repr {f : Nat → Nat} (h : Aff3 f) (x : Nat) (hx : x < 16) :
    f x = lin (colsOf f) x ^^^ f 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, b1, b2, b4, b8, b12⟩ := split_bits ⟨x, hx⟩
  simp only at e1 e2 e3 e4 e5 e6 b1 b2 b4 b8 b12
  have k1 : f x = f (x &&& 1) ^^^ f (x &&& 2) ^^^ f (x &&& 12) := by
    conv => lhs; rw [e1]
    exact h _ _ _ b1 b2 b12
  have k2 : f (x &&& 12) = f (x &&& 4) ^^^ f (x &&& 8) ^^^ f 0 := by
    rw [e2]; exact h _ _ _ b4 b8 (by decide)
  have hif : ∀ (c : Bool) (n : Nat), f (if c then n else 0) = if c then f n else f 0 := by
    intro c n; cases c <;> rfl
  rw [k1, k2, e3, e4, e5, e6, hif, hif, hif, hif]
  exact xor_identity x (f 0) (f 1) (f 2) (f 4) (f 8)

theorem xor_lt16' {x y : Nat} (hx : x < 16) (hy : y < 16) : x ^^^ y < 16 :=
  Nat.xor_lt_two_pow (n := 4) hx hy

theorem aff3_of_lin (C : List Nat) (c : Nat) (f : Nat → Nat) (hf : ∀ x, x < 16 → f x = lin C x ^^^ c) :
    Aff3 f := by
  intro x y z hx hy hz
  rw [hf _ (xor_lt16' (xor_lt16' hx hy) hz), hf x hx, hf y hy, hf z hz, lin_xor, lin_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases (lin C x).testBit i <;> cases (lin C y).testBit i <;> cases (lin C z).testBit i <;>
    cases c.testBit i <;> rfl

/-! ## Permutations of `Fin 16` as functions on `Nat` -/

abbrev P16 := Equiv.Perm (Fin 16)

def fn (p : P16) (n : Nat) : Nat := if h : n < 16 then (p ⟨n, h⟩).val else 0

theorem fn_lt (p : P16) (n : Nat) : fn p n < 16 := by
  unfold fn; split
  · exact (p _).isLt
  · decide

theorem fn_fin (p : P16) (x : Fin 16) : fn p x.val = (p x).val := by simp [fn, x.isLt]

theorem fn_mul (p q : P16) (n : Nat) (hn : n < 16) : fn (p * q) n = fn p (fn q n) := by
  simp [fn, hn, Equiv.Perm.mul_apply, (q ⟨n, hn⟩).isLt]

theorem fn_one (n : Nat) (hn : n < 16) : fn 1 n = n := by simp [fn, hn]

theorem fn_inj (p : P16) (x y : Nat) (hx : x < 16) (hy : y < 16) (h : fn p x = fn p y) : x = y := by
  simp only [fn, hx, hy, dite_true] at h
  have := p.injective (Fin.ext h)
  simpa using congrArg Fin.val this

theorem fn_inv_cancel (p : P16) (n : Nat) (hn : n < 16) : fn p (fn p⁻¹ n) = n := by
  rw [← fn_mul _ _ _ hn]; simp [fn_one n hn]

/-- The affine permutations. -/
def AffSub : Subgroup P16 where
  carrier := {p | Aff3 (fn p)}
  one_mem' := by
    intro x y z hx hy hz
    simp only [fn_one _ (xor_lt16' (xor_lt16' hx hy) hz), fn_one x hx, fn_one y hy, fn_one z hz]
  mul_mem' := by
    intro p q hp hq x y z hx hy hz
    simp only [Set.mem_ofPred_eq] at hp hq
    rw [fn_mul _ _ _ (xor_lt16' (xor_lt16' hx hy) hz), fn_mul _ _ _ hx, fn_mul _ _ _ hy,
      fn_mul _ _ _ hz, hq x y z hx hy hz]
    exact hp _ _ _ (fn_lt _ _) (fn_lt _ _) (fn_lt _ _)
  inv_mem' := by
    intro p hp x y z hx hy hz
    simp only [Set.mem_ofPred_eq] at hp
    have hs := xor_lt16' (xor_lt16' (fn_lt p⁻¹ x) (fn_lt p⁻¹ y)) (fn_lt p⁻¹ z)
    apply fn_inj p _ _ (fn_lt _ _) hs
    rw [fn_inv_cancel p _ (xor_lt16' (xor_lt16' hx hy) hz), hp _ _ _ (fn_lt _ _) (fn_lt _ _) (fn_lt _ _),
      fn_inv_cancel p x hx, fn_inv_cancel p y hy, fn_inv_cancel p z hz]

theorem aff_invertible (p : P16) (hp : p ∈ AffSub) : Invertible (colsOf (fn p)) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h0 := fn_lt p 0
    match i with
    | 0 => exact xor_lt16' (fn_lt p 1) h0
    | 1 => exact xor_lt16' (fn_lt p 2) h0
    | 2 => exact xor_lt16' (fn_lt p 4) h0
    | 3 => exact xor_lt16' (fn_lt p 8) h0
  · intro x y hxy
    have ex := aff_repr hp x x.isLt
    have ey := aff_repr hp y y.isLt
    apply Fin.ext
    apply fn_inj p _ _ x.isLt y.isLt
    rw [ex, ey, hxy]

/-! ## Tables -/

def tblOf (p : P16) : List Nat := (List.range 16).map (fn p)

theorem getD_tblOf (p : P16) (x : Nat) (hx : x < 16) : (tblOf p).getD x 0 = fn p x := by
  simp [tblOf, List.getD_eq_getElem?_getD, hx]

theorem eq_range_map (t : List Nat) (ht : t.length = 16) : t = (List.range 16).map (t.getD · 0) := by
  apply List.ext_getElem (by simp [ht])
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, h1]

/-- A table whose entries on `0..15` are distinct values below 16. -/
def PermT (t : List Nat) : Prop :=
  (∀ x, x < 16 → t.getD x 0 < 16) ∧ ∀ x, x < 16 → ∀ y, y < 16 → t.getD x 0 = t.getD y 0 → x = y

instance (t : List Nat) : Decidable (PermT t) := by unfold PermT; infer_instance

noncomputable def tblPerm (t : List Nat) (h : PermT t) : P16 :=
  Equiv.ofBijective (fun x : Fin 16 => (⟨t.getD x.val 0, h.1 _ x.isLt⟩ : Fin 16))
    (Finite.injective_iff_bijective.mp (by
      intro x y hxy
      exact Fin.ext (h.2 _ x.isLt _ y.isLt (congrArg Fin.val hxy))))

theorem fn_tblPerm (t : List Nat) (h : PermT t) (n : Nat) (hn : n < 16) : fn (tblPerm t h) n = t.getD n 0 := by
  simp [fn, hn, tblPerm]

theorem tblPerm_tblOf (p : P16) (h : PermT (tblOf p)) : tblPerm (tblOf p) h = p := by
  ext x
  rw [← fn_fin, fn_tblPerm _ _ _ x.isLt, getD_tblOf _ _ x.isLt, fn_fin]

theorem tblOf_tblPerm (t : List Nat) (h : PermT t) (ht : t.length = 16) : tblOf (tblPerm t h) = t := by
  conv => rhs; rw [eq_range_map t ht]
  apply List.map_congr_left
  intro x hx
  exact fn_tblPerm t h x (List.mem_range.mp hx)

theorem permT_tblOf (p : P16) : PermT (tblOf p) := by
  refine ⟨fun x hx => by rw [getD_tblOf _ _ hx]; exact fn_lt _ _, fun x hx y hy hxy => ?_⟩
  rw [getD_tblOf _ _ hx, getD_tblOf _ _ hy] at hxy
  exact fn_inj p x y hx hy hxy

/-! ## Affine tables -/

theorem mem_affPairs (pa : List Nat × Nat) : pa ∈ affPairs ↔ pa.1 ∈ allA ∧ pa.2 < 16 := by
  obtain ⟨A, a⟩ := pa
  simp only [affPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨A', hA', a', ha', rfl, rfl⟩; exact ⟨hA', ha'⟩
  · rintro ⟨hA, ha⟩; exact ⟨A, hA, a, ha, rfl, rfl⟩

theorem mem_affTbls (t : List Nat) : t ∈ affTbls ↔ ∃ A ∈ allA, ∃ a, a < 16 ∧ t = affTbl A a := by
  simp only [affTbls, List.mem_map]
  constructor
  · rintro ⟨⟨A, a⟩, hpa, rfl⟩
    obtain ⟨hA, ha⟩ := (mem_affPairs _).mp hpa
    exact ⟨A, hA, a, ha, rfl⟩
  · rintro ⟨A, hA, a, ha, rfl⟩
    exact ⟨(A, a), (mem_affPairs _).mpr ⟨hA, ha⟩, rfl⟩

theorem invertible_of_mem_allA {A : List Nat} (hA : A ∈ allA) : Invertible A := by
  simp only [allA, List.mem_filter, decide_eq_true_eq] at hA
  exact hA.2

theorem getD_affTbl (A : List Nat) (a x : Nat) (hx : x < 16) : (affTbl A a).getD x 0 = lin A x ^^^ a := by
  simp [affTbl, List.getD_eq_getElem?_getD, hx]

theorem permT_affTbl (A : List Nat) (hA : Invertible A) (a : Nat) (ha : a < 16) : PermT (affTbl A a) := by
  refine ⟨fun x hx => by rw [getD_affTbl _ _ _ hx]; exact xor_lt16' (lin_lt A hA x) ha, ?_⟩
  intro x hx y hy hxy
  rw [getD_affTbl _ _ _ hx, getD_affTbl _ _ _ hy] at hxy
  have : lin A x = lin A y := by
    have := congrArg (· ^^^ a) hxy
    simpa [Nat.xor_assoc] using this
  exact lin_inj A hA x y hx hy this

theorem permT_of_mem (t : List Nat) (ht : t ∈ affTbls) : PermT t := by
  obtain ⟨A, hA, a, ha, rfl⟩ := (mem_affTbls t).mp ht
  exact permT_affTbl A (invertible_of_mem_allA hA) a ha

theorem length_of_mem (t : List Nat) (ht : t ∈ affTbls) : t.length = 16 := by
  obtain ⟨A, _, a, _, rfl⟩ := (mem_affTbls t).mp ht
  simp [affTbl]

theorem tblOf_mem (p : P16) (hp : p ∈ AffSub) : tblOf p ∈ affTbls := by
  rw [mem_affTbls]
  have hinv := aff_invertible p hp
  refine ⟨colsOf (fn p), ?_, fn p 0, fn_lt _ _, ?_⟩
  · have := mem_allA _ hinv
    simpa [colsOf] using this
  · apply List.map_congr_left
    intro x hx
    exact aff_repr hp x (List.mem_range.mp hx)

theorem tblPerm_mem (t : List Nat) (ht : t ∈ affTbls) : tblPerm t (permT_of_mem t ht) ∈ AffSub := by
  obtain ⟨A, _, a, _, rfl⟩ := (mem_affTbls _).mp ht
  show Aff3 _
  apply aff3_of_lin A a
  intro x hx
  rw [fn_tblPerm _ _ _ hx, getD_affTbl _ _ _ hx]

theorem affTbls_nodup : affTbls.Nodup := by
  have h1 : ((affTbls.map Classes.code).mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≠ ·) :=
    List.Pairwise.imp (fun h => Nat.ne_of_lt h) affTbls_codes_sorted
  have h2 : (affTbls.map Classes.code).Nodup :=
    (List.mergeSort_perm (affTbls.map Classes.code) (fun a b => decide (a ≤ b))).nodup_iff.mp h1
  exact List.Nodup.of_map Classes.code h2

theorem affPairs_nodup : affPairs.Nodup :=
  List.Nodup.of_map (fun pa : List Nat × Nat => affTbl pa.1 pa.2) affTbls_nodup

theorem allA_four (A : List Nat) (hA : A ∈ allA) : ∃ c0 c1 c2 c3, A = [c0, c1, c2, c3] := by
  simp only [allA, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hA
  obtain ⟨⟨c0, _, c1, _, c2, _, c3, _, rfl⟩, _⟩ := hA
  exact ⟨c0, c1, c2, c3, rfl⟩

theorem natCard_mem_list {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    Nat.card {x // x ∈ l} = l.length := by
  rw [← List.toFinset_card_of_nodup hl, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)

noncomputable def affEquiv : AffSub ≃ {t // t ∈ affTbls} where
  toFun p := ⟨tblOf p, tblOf_mem p p.2⟩
  invFun t := ⟨tblPerm t (permT_of_mem t t.2), tblPerm_mem t t.2⟩
  left_inv p := Subtype.ext (tblPerm_tblOf p (permT_tblOf p))
  right_inv t := Subtype.ext (tblOf_tblPerm t (permT_of_mem t t.2) (length_of_mem t t.2))

theorem card_affSub : Nat.card AffSub = 322560 := by
  rw [Nat.card_congr affEquiv, natCard_mem_list _ affTbls_nodup, affTbls_length]

/-! ## The action -/

abbrev G := AffSub × AffSub

/-- `G` acts on S-boxes from both sides. -/
instance : MulAction G P16 where
  smul fg S := (fg.2 : P16) * S * (fg.1 : P16)⁻¹
  one_smul S := by show (1 : P16) * S * (1 : P16)⁻¹ = S; simp
  mul_smul a b S := by
    show ((a.2 * b.2 : AffSub) : P16) * S * ((a.1 * b.1 : AffSub) : P16)⁻¹ =
      (a.2 : P16) * ((b.2 : P16) * S * (b.1 : P16)⁻¹) * (a.1 : P16)⁻¹
    simp [mul_assoc, mul_inv_rev]

theorem smul_def (fg : G) (S : P16) : fg • S = (fg.2 : P16) * S * (fg.1 : P16)⁻¹ := rfl

theorem card_G : Nat.card G = 322560 ^ 2 := by
  rw [Nat.card_prod, card_affSub, Nat.pow_two]

/-! ## Stabilisers -/

theorem isAffF_congr (h h' : Nat → Nat) (he : ∀ x, x < 16 → h x = h' x) : isAffF h = isAffF h' := by
  unfold isAffF
  simp only [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 4 (by decide), he 8 (by decide)]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro H x hx; rw [← he x (List.mem_range.mp hx)]; exact H x hx
  · intro H x hx; rw [he x (List.mem_range.mp hx)]; exact H x hx

theorem isAffF_iff (h : Nat → Nat) : isAffF h = true ↔ Aff3 h := by
  constructor
  · intro hc
    apply aff3_of_lin (colsOf h) (h 0)
    intro x hx
    unfold isAffF at hc
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    exact hc x hx
  · intro ha
    unfold isAffF
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro x hx
    exact aff_repr ha x hx

/-- The canonical form as a permutation. -/
noncomputable def kPerm (K : List Nat) : P16 := if h : PermT K then tblPerm K h else 1

theorem invT_getD (K : List Nat) (hK : PermT K) (hlen : K.length = 16) (y : Nat) (hy : y < 16) :
    (invT K).getD y 0 = fn (kPerm K)⁻¹ y := by
  have hk : kPerm K = tblPerm K hK := dif_pos hK
  have hval : K.getD (fn (kPerm K)⁻¹ y) 0 = y := by
    rw [← fn_tblPerm K hK _ (fn_lt _ _), ← hk, fn_inv_cancel _ _ hy]
  simp only [invT, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy,
    Option.map_some, Option.getD_some]
  have hlt := fn_lt (kPerm K)⁻¹ y
  have hmem : y ∈ K := by
    rw [← hval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have hidx : K.idxOf y < K.length := List.idxOf_lt_length_of_mem hmem
  have h1 : K[K.idxOf y] = y := List.getElem_idxOf hidx
  apply hK.2 _ (by omega) _ hlt
  rw [hval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simpa using h1

/-- The affine permutation `x ↦ lin A x ⊕ a`. -/
noncomputable def affPerm (A : List Nat) (hA : Invertible A) (a : Nat) (ha : a < 16) : P16 :=
  tblPerm (affTbl A a) (permT_affTbl A hA a ha)

theorem fn_affPerm (A : List Nat) (hA : Invertible A) (a : Nat) (ha : a < 16) (z : Nat) (hz : z < 16) :
    fn (affPerm A hA a ha) z = lin A z ^^^ a := by
  rw [affPerm, fn_tblPerm _ _ _ hz, getD_affTbl _ _ _ hz]

theorem affPerm_mem (A : List Nat) (hA : Invertible A) (a : Nat) (ha : a < 16) : affPerm A hA a ha ∈ AffSub :=
  aff3_of_lin A a _ (fn_affPerm A hA a ha)

theorem affPerm_self (p : P16) (hp : p ∈ AffSub) :
    affPerm (colsOf (fn p)) (aff_invertible p hp) (fn p 0) (fn_lt _ _) = p := by
  ext x
  rw [← fn_fin, fn_affPerm _ _ _ _ _ x.isLt, ← aff_repr hp _ x.isLt, fn_fin]

theorem conjQ_iff (K : List Nat) (hK : PermT K) (hlen : K.length = 16) (A : List Nat) (hA : Invertible A)
    (a : Nat) (ha : a < 16) :
    conjQ K.toArray (invT K).toArray A a = true ↔ kPerm K * affPerm A hA a ha * (kPerm K)⁻¹ ∈ AffSub := by
  have hk : kPerm K = tblPerm K hK := dif_pos hK
  unfold conjQ
  rw [isAffF_congr _ (fn (kPerm K * affPerm A hA a ha * (kPerm K)⁻¹)), isAffF_iff]
  · rfl
  intro y hy
  have hz := fn_lt (kPerm K)⁻¹ y
  have e1 : (invT K).toArray.getD y 0 = fn (kPerm K)⁻¹ y := by
    rw [← invT_getD K hK hlen y hy]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [e1, fn_mul _ _ _ hy, fn_mul _ _ _ hz, fn_affPerm _ _ _ _ _ hz, hk,
    fn_tblPerm _ _ _ (xor_lt16' (lin_lt A hA _) ha)]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem stab_iff (K : P16) (f g : P16) : g * K * f⁻¹ = K ↔ g = K * f * K⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

theorem colsOf_affPerm (A : List Nat) (hA : A ∈ allA) (a : Nat) (ha : a < 16) :
    colsOf (fn (affPerm A (invertible_of_mem_allA hA) a ha)) = A ∧
      fn (affPerm A (invertible_of_mem_allA hA) a ha) 0 = a := by
  obtain ⟨c0, c1, c2, c3, rfl⟩ := allA_four A hA
  simp only [colsOf, fn_affPerm _ _ _ _ _ (by decide : (0 : Nat) < 16),
    fn_affPerm _ _ _ _ _ (by decide : (1 : Nat) < 16), fn_affPerm _ _ _ _ _ (by decide : (2 : Nat) < 16),
    fn_affPerm _ _ _ _ _ (by decide : (4 : Nat) < 16), fn_affPerm _ _ _ _ _ (by decide : (8 : Nat) < 16)]
  simp +decide [lin, Nat.xor_assoc]

/-- The pairs `(A, a)` counted by `stabCount`. -/
def stabPairs (K : List Nat) : List (List Nat × Nat) :=
  affPairs.filter fun pa => conjQ K.toArray (invT K).toArray pa.1 pa.2

theorem stabCount_eq (K : List Nat) : stabCount K = (stabPairs K).length := rfl

noncomputable def stabEquiv (K : List Nat) (hK : PermT K) (hlen : K.length = 16) :
    MulAction.stabilizer G (kPerm K) ≃ {pa // pa ∈ stabPairs K} where
  toFun s := ⟨(colsOf (fn (s.1.1 : P16)), fn (s.1.1 : P16) 0), by
    obtain ⟨⟨f, g⟩, hs⟩ := s
    rw [MulAction.mem_stabilizer_iff] at hs
    have hs' : (g : P16) * kPerm K * (f : P16)⁻¹ = kPerm K := hs
    rw [stab_iff] at hs'
    have hinv := aff_invertible _ f.2
    refine List.mem_filter.mpr ⟨(mem_affPairs _).mpr ⟨?_, by dsimp only; exact fn_lt _ _⟩, ?_⟩
    · have := mem_allA _ hinv
      simpa [colsOf] using this
    · simp only
      rw [conjQ_iff K hK hlen _ hinv _ (fn_lt _ _), affPerm_self _ f.2, ← hs']
      exact g.2⟩
  invFun pa :=
    have hp := (mem_affPairs _).mp (List.mem_filter.mp pa.2).1
    ⟨(⟨affPerm pa.1.1 (invertible_of_mem_allA hp.1) pa.1.2 hp.2, affPerm_mem _ _ _ _⟩,
      ⟨kPerm K * affPerm pa.1.1 (invertible_of_mem_allA hp.1) pa.1.2 hp.2 * (kPerm K)⁻¹,
        (conjQ_iff K hK hlen _ _ _ _).mp (List.mem_filter.mp pa.2).2⟩), by
      rw [MulAction.mem_stabilizer_iff]
      exact (stab_iff _ _ _).mpr rfl⟩
  left_inv s := by
    obtain ⟨⟨f, g⟩, hs⟩ := s
    rw [MulAction.mem_stabilizer_iff] at hs
    have hs' : (g : P16) * kPerm K * (f : P16)⁻¹ = kPerm K := hs
    rw [stab_iff] at hs'
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (affPerm_self _ f.2)
    · apply Subtype.ext
      show kPerm K * affPerm _ _ _ _ * (kPerm K)⁻¹ = g
      rw [affPerm_self _ f.2, hs']
  right_inv pa := by
    obtain ⟨⟨A, a⟩, hpa⟩ := pa
    have hp := (mem_affPairs _).mp (List.mem_filter.mp hpa).1
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := colsOf_affPerm A hp.1 a hp.2
    simp only [Prod.mk.injEq]
    exact ⟨h1, h2⟩

theorem card_stab (K : List Nat) (hK : PermT K) (hlen : K.length = 16) :
    Nat.card (MulAction.stabilizer G (kPerm K)) = stabCount K := by
  rw [Nat.card_congr (stabEquiv K hK hlen), natCard_mem_list (stabPairs K) (affPairs_nodup.filter _),
    stabCount_eq]

theorem card_orbit (K : List Nat) (hK : PermT K) (hlen : K.length = 16) :
    Nat.card (MulAction.orbit G (kPerm K)) = 322560 ^ 2 / stabCount K := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (kPerm K))
  rw [Nat.card_prod, card_stab K hK hlen, card_G] at h
  have hpos : 0 < stabCount K := by
    rcases Nat.eq_zero_or_pos (stabCount K) with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  rw [← h, Nat.mul_div_cancel _ hpos]

/-! ## Orbits are classes -/

/-- An element of the orbit of `K` is an affine equivalent of `K`, as in `Classes.lean`. -/
theorem affineEquiv_of_orbit (K : List Nat) (hK : PermT K) (S : P16)
    (hS : S ∈ MulAction.orbit G (kPerm K)) :
    ∃ A a B b, AffineEquiv (tblOf S) K A a B b := by
  obtain ⟨⟨f, g⟩, rfl⟩ := hS
  have hk : kPerm K = tblPerm K hK := dif_pos hK
  have hfi : (f : P16)⁻¹ ∈ AffSub := AffSub.inv_mem f.2
  refine ⟨colsOf (fn (f : P16)⁻¹), fn (f : P16)⁻¹ 0, colsOf (fn g), fn g 0,
    aff_invertible _ hfi, aff_invertible _ g.2, fn_lt _ _, fn_lt _ _, ?_⟩
  intro x
  rw [getD_tblOf _ _ x.isLt]
  show fn ((g : P16) * kPerm K * (f : P16)⁻¹) x.val = _
  rw [fn_mul _ _ _ x.isLt, fn_mul _ _ _ (fn_lt _ _), aff_repr g.2 _ (fn_lt _ _), hk,
    fn_tblPerm _ _ _ (fn_lt _ _), aff_repr hfi _ x.isLt]

theorem lexLE_antisymm : ∀ l m : List Nat, l.length = m.length → lexLE l m = true → lexLE m l = true → l = m
  | [], [], _, _, _ => rfl
  | a :: l, b :: m, hlen, h1, h2 => by
    simp only [lexLE, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2
    have hab : a = b := by omega
    subst hab
    have := lexLE_antisymm l m (by simpa using hlen) (h1.resolve_left (by omega)).2 (h2.resolve_left (by omega)).2
    rw [this]

theorem first16_eq (t : List Nat) (ht : t.length = 16) : first16 t = t := (eq_range_map t ht).symm

theorem rows_ok : rows.all (fun r => decide (PermT r.canon) && r.canon.length == 16) = true := by
  decide +kernel

theorem row_ok (r : Row) (hr : r ∈ rows) : PermT r.canon ∧ r.canon.length = 16 := by
  have := List.all_eq_true.mp rows_ok r hr
  simpa using this

open Classical in
noncomputable def orbFin (r : Row) : Finset P16 :=
  Finset.univ.filter fun S => S ∈ MulAction.orbit G (kPerm r.canon)

open Classical in
theorem card_orbFin (r : Row) (hr : r ∈ rows) : (orbFin r).card = 322560 ^ 2 / stabCount r.canon := by
  obtain ⟨hK, hlen⟩ := row_ok r hr
  rw [← card_orbit _ hK hlen, orbFin, ← Fintype.card_subtype, Nat.card_eq_fintype_card]

theorem disjoint_orbFin (r r' : Row) (hr : r ∈ rows) (hr' : r' ∈ rows) (hne : r.canon ≠ r'.canon) :
    Disjoint (orbFin r) (orbFin r') := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  simp only [orbFin, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨hK, hlen⟩ := row_ok r hr
  obtain ⟨hK', hlen'⟩ := row_ok r' hr'
  -- both canonical forms lie in one orbit
  have e1 := MulAction.orbit_eq_iff.mpr h1
  have e2 := MulAction.orbit_eq_iff.mpr h2
  have hsame : kPerm r'.canon ∈ MulAction.orbit G (kPerm r.canon) :=
    MulAction.orbit_eq_iff.mp (e2.symm.trans e1)
  have hsame' : kPerm r.canon ∈ MulAction.orbit G (kPerm r'.canon) :=
    MulAction.orbit_eq_iff.mp (e1.symm.trans e2)
  have hk : tblOf (kPerm r.canon) = r.canon := by
    rw [show kPerm r.canon = tblPerm r.canon hK from dif_pos hK, tblOf_tblPerm _ _ hlen]
  have hk' : tblOf (kPerm r'.canon) = r'.canon := by
    rw [show kPerm r'.canon = tblPerm r'.canon hK' from dif_pos hK', tblOf_tblPerm _ _ hlen']
  obtain ⟨A, a, B, b, he⟩ := affineEquiv_of_orbit r.canon hK _ hsame
  obtain ⟨A', a', B', b', he'⟩ := affineEquiv_of_orbit r'.canon hK' _ hsame'
  rw [hk'] at he
  rw [hk] at he'
  have l1 := canons_smallest r hr _ A a B b he
  have l2 := canons_smallest r' hr' _ A' a' B' b' he'
  rw [first16_eq _ hlen, first16_eq _ hlen'] at l1 l2
  exact hne (lexLE_antisymm _ _ (by rw [hlen, hlen']) l1 l2)

def unionAll (l : List (Finset P16)) : Finset P16 := l.foldr (fun a b => a ∪ b) ∅

theorem card_foldr_union (l : List (Finset P16)) (h : l.Pairwise Disjoint) :
    (unionAll l).card = (l.map Finset.card).sum := by
  induction l with
  | nil => simp [unionAll]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    simp only [unionAll, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.card_union_of_disjoint, ih h.2]
    rw [Finset.disjoint_left]
    intro x hxa hxl
    have : ∀ (l : List (Finset P16)), x ∈ l.foldr (fun a b => a ∪ b) ∅ → ∃ s ∈ l, x ∈ s := by
      intro l hx
      induction l with
      | nil => simp at hx
      | cons s l ih2 =>
        simp only [List.foldr_cons, Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact ⟨s, by simp, hx⟩
        · obtain ⟨s', hs', hx'⟩ := ih2 hx
          exact ⟨s', by simp [hs'], hx'⟩
    obtain ⟨s, hs, hxs⟩ := this l hxl
    exact Finset.disjoint_left.mp (h.1 s hs) hxa hxs

theorem mem_foldr_union (l : List (Finset P16)) (x : P16) (hx : x ∈ unionAll l) :
    ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp [unionAll] at hx
  | cons s l ih =>
    simp only [unionAll, List.foldr_cons, Finset.mem_union] at hx ih
    rcases hx with hx | hx
    · exact ⟨s, by simp, hx⟩
    · obtain ⟨s', hs', hx'⟩ := ih hx
      exact ⟨s', by simp [hs'], hx'⟩

theorem orbit_sum : (stabCounts.map fun s => 322560 ^ 2 / s).sum = Nat.factorial 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Coverage.** Every permutation of `Fin 16` is affine equivalent to the
canonical form of some row of appendix C. -/
theorem coverage (p : Equiv.Perm (Fin 16)) :
    ∃ r ∈ rows, ∃ A a B b, AffineEquiv (tblOf p) r.canon A a B b := by
  let U := unionAll (rows.map orbFin)
  have hdisj : (rows.map orbFin).Pairwise Disjoint := by
    rw [List.pairwise_map]
    have hnd : (rows.map Row.canon).Nodup := canons_nodup
    rw [List.Nodup, List.pairwise_map] at hnd
    exact hnd.imp_of_mem fun hr hr' hne => disjoint_orbFin _ _ hr hr' hne
  have hcard : U.card = Fintype.card P16 := by
    rw [card_foldr_union _ hdisj, List.map_map]
    have : (rows.map (Finset.card ∘ orbFin)) = rows.map (fun r => 322560 ^ 2 / stabCount r.canon) :=
      List.map_congr_left fun r hr => card_orbFin r hr
    rw [this]
    have h2 : rows.map (fun r => 322560 ^ 2 / stabCount r.canon) =
        (rows.map fun r => stabCount r.canon).map (fun s => 322560 ^ 2 / s) := by
      simp [List.map_map, Function.comp_def]
    rw [h2, stabCounts_eq, orbit_sum]
    show Nat.factorial 16 = Fintype.card P16
    rw [Fintype.card_perm, Fintype.card_fin]
  have hU := Finset.eq_univ_of_card U hcard
  have hp : p ∈ unionAll (rows.map orbFin) := by
    show p ∈ U
    rw [hU]; exact Finset.mem_univ _
  obtain ⟨s, hs, hps⟩ := mem_foldr_union (rows.map orbFin) p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  simp only [orbFin, Finset.mem_filter, Finset.mem_univ, true_and] at hps
  exact ⟨r, hr, affineEquiv_of_orbit r.canon (row_ok r hr).1 _ hps⟩

end Ternlog.Coverage
