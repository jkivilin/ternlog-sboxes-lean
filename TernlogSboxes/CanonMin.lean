import TernlogSboxes.Classes

/-!
# Canonical forms are lexicographically smallest

D.8: the canonical form of `S` is the lexicographically smallest
`B·S(A·x ⊕ a) ⊕ b`. For fixed `A, a` the best `B, b` are found greedily: XOR
every value with the value at `x = 0`, then map each value outside the span of
the earlier ones to the next power of two.

`greedy_le` proves once that the greedy table is at most every `B, b` choice
(only linearity and injectivity of `B` are used). `fuse` walks the greedy table
against `K` and stops at the first difference; `canon_smallest` turns a passing
check over all invertible `A` and all `a` into: `K` is at most every member
`B·K(A·x ⊕ a) ⊕ b` of its class.
-/

namespace Ternlog.Classes

/-! ## Lexicographic order on tables -/

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: l, b :: m => decide (a < b) || (a == b && lexLE l m)

/-- The 16 entries of a table. -/
def first16 (T : List Nat) : List Nat := (List.range 16).map fun x => T.getD x 0

/-! ## Linear maps -/

private theorem xor_bits : ∀ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool,
    (((a0 ^^ b0) && c0 ^^ (a1 ^^ b1) && c1) ^^ (a2 ^^ b2) && c2 ^^ (a3 ^^ b3) && c3) =
      ((((a0 && c0 ^^ a1 && c1) ^^ a2 && c2) ^^ a3 && c3) ^^
        (((b0 && c0 ^^ b1 && c1) ^^ b2 && c2) ^^ b3 && c3)) := by
  decide

theorem lin_xor (B : List Nat) (u v : Nat) : lin B (u ^^^ v) = lin B u ^^^ lin B v := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h : ∀ (p : Bool) (c : Nat), (if p = true then c else 0).testBit i = (p && c.testBit i) := by
    intro p c; cases p <;> simp
  simp only [lin, Nat.testBit_xor, h]
  exact xor_bits _ _ _ _ _ _ _ _ _ _ _ _

theorem lin_zero (B : List Nat) : lin B 0 = 0 := by simp [lin]

theorem xor_lt16 {x y : Nat} (hx : x < 16) (hy : y < 16) : x ^^^ y < 16 :=
  Nat.xor_lt_two_pow (n := 4) hx hy

theorem lin_lt (B : List Nat) (hB : Invertible B) (x : Nat) : lin B x < 16 := by
  have h := hB.1
  have b0 := h 0; have b1 := h 1; have b2 := h 2; have b3 := h 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at b0 b1 b2 b3
  unfold lin
  apply xor_lt16 (xor_lt16 (xor_lt16 ?_ ?_) ?_) ?_ <;> split <;> first | assumption | omega

theorem lin_inj (B : List Nat) (hB : Invertible B) (x y : Nat) (hx : x < 16) (hy : y < 16)
    (h : lin B x = lin B y) : x = y :=
  congrArg Fin.val (hB.2 ⟨x, hx⟩ ⟨y, hy⟩ h)

/-! ## The fused greedy check -/

/-- The image of `u` under the partial map `P`, if `u` is in its span. -/
def lookupP (P : List (Nat × Nat)) (u : Nat) : Option Nat := (P.find? (·.1 == u)).map (·.2)

/-- Compare `K` with the greedy table of `T` at positions `xs`. `P` maps the span
so far to its images `[0, 2^k)`; `t0` is `T 0`. -/
def fuse (K : List Nat) (T : Nat → Nat) (t0 : Nat) : List (Nat × Nat) → Nat → List Nat → Bool
  | _, _, [] => true
  | P, k, x :: xs =>
    let u := T x ^^^ t0
    match lookupP P u with
    | some g =>
      if K.getD x 0 < g then true else if g < K.getD x 0 then false else fuse K T t0 P k xs
    | none =>
      if K.getD x 0 < 2 ^ k then true else if 2 ^ k < K.getD x 0 then false
      else fuse K T t0 (P ++ P.map fun e => (e.1 ^^^ u, e.2 ^^^ 2 ^ k)) (k + 1) xs

/-- `P` agrees with `B` and its images cover `[0, 2^k)`. -/
def PInv (B : List Nat) (P : List (Nat × Nat)) (k : Nat) : Prop :=
  (∀ e ∈ P, e.1 < 16 ∧ lin B e.1 = e.2) ∧ ∀ w, w < 2 ^ k → ∃ e ∈ P, e.2 = w

private theorem cover_step : ∀ k w : Fin 16, k.val < 4 → w.val < 2 ^ (k.val + 1) → ¬ w.val < 2 ^ k.val →
    (w.val ^^^ 2 ^ k.val) < 2 ^ k.val ∧ (w.val ^^^ 2 ^ k.val) ^^^ 2 ^ k.val = w.val := by
  decide

theorem fuse_sound (K : List Nat) (T : Nat → Nat) (t0 : Nat) (B : List Nat) (hB : Invertible B)
    (hT : ∀ x, x < 16 → T x < 16) (ht0 : t0 < 16) :
    ∀ (xs : List Nat) (P : List (Nat × Nat)) (k : Nat), (∀ x ∈ xs, x < 16) → PInv B P k →
      fuse K T t0 P k xs = true →
      lexLE (xs.map fun x => K.getD x 0) (xs.map fun x => lin B (T x ^^^ t0)) = true
  | [], _, _, _, _, _ => rfl
  | x :: xs, P, k, hxs, ⟨hP1, hP2⟩, hf => by
    have hx : x < 16 := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y < 16 := fun y hy => hxs y (by simp [hy])
    have hu : T x ^^^ t0 < 16 := xor_lt16 (hT x hx) ht0
    simp only [List.map_cons, lexLE, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq]
    unfold fuse at hf
    simp only at hf
    split at hf
    · -- the value is in the span: the greedy value is forced
      rename_i g hg
      simp only [lookupP, Option.map_eq_some_iff] at hg
      obtain ⟨e, he, rfl⟩ := hg
      have hem := List.mem_of_find?_eq_some he
      have heq : e.1 = T x ^^^ t0 := by simpa using List.find?_some he
      have hV : lin B (T x ^^^ t0) = e.2 := by rw [← heq]; exact (hP1 e hem).2
      rw [hV]
      split at hf
      · exact Or.inl (by assumption)
      · split at hf
        · exact absurd hf (by simp)
        · right
          exact ⟨by omega, fuse_sound K T t0 B hB hT ht0 xs P k hxs' ⟨hP1, hP2⟩ hf⟩
    · -- a new value: the greedy value is the next power of two, and B's is at least that
      rename_i hg
      simp only [lookupP, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq] at hg
      have hge : 2 ^ k ≤ lin B (T x ^^^ t0) := by
        apply Nat.le_of_not_lt
        intro hlt
        obtain ⟨e, he, hew⟩ := hP2 _ hlt
        have := lin_inj B hB _ _ (hP1 e he).1 hu ((hP1 e he).2.trans hew)
        exact hg e he this
      split at hf
      · exact Or.inl (by omega)
      · split at hf
        · exact absurd hf (by simp)
        · rename_i h1 h2
          have hK : K.getD x 0 = 2 ^ k := by omega
          by_cases hlt : K.getD x 0 < lin B (T x ^^^ t0)
          · exact Or.inl hlt
          · right
            have hV : lin B (T x ^^^ t0) = 2 ^ k := by omega
            refine ⟨by omega, fuse_sound K T t0 B hB hT ht0 xs _ (k + 1) hxs' ⟨?_, ?_⟩ hf⟩
            · intro e he
              simp only [List.mem_append, List.mem_map] at he
              rcases he with he | ⟨e', he', rfl⟩
              · exact hP1 e he
              · refine ⟨xor_lt16 (hP1 e' he').1 hu, ?_⟩
                simp only
                rw [lin_xor, (hP1 e' he').2, hV]
            · intro w hw
              have hk : k < 4 := by
                have := lin_lt B hB (T x ^^^ t0)
                apply Nat.lt_of_not_le; intro h4
                have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h4
                omega
              by_cases hwk : w < 2 ^ k
              · obtain ⟨e, he, hew⟩ := hP2 w hwk
                exact ⟨e, List.mem_append_left _ he, hew⟩
              · have hw16 : w < 16 := by
                  have : 2 ^ (k + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
                obtain ⟨c1, c2⟩ := cover_step ⟨k, by omega⟩ ⟨w, hw16⟩ hk hw hwk
                obtain ⟨e, he, hew⟩ := hP2 _ c1
                refine ⟨(e.1 ^^^ (T x ^^^ t0), e.2 ^^^ 2 ^ k),
                  List.mem_append_right _ (List.mem_map_of_mem he), ?_⟩
                simp only [hew, c2]

/-! ## Enumerating the input maps -/

def allA : List (List Nat) :=
  ((List.range 16).flatMap fun c0 => (List.range 16).flatMap fun c1 => (List.range 16).flatMap fun c2 =>
    (List.range 16).map fun c3 => [c0, c1, c2, c3]).filter fun A => decide (Invertible A)

/-- The check for one class: `K` starts with 0, has entries below 16, and is at
most the greedy table for every invertible `A` and every `a`. -/
def canonCheck (K : List Nat) : Bool :=
  K.getD 0 0 == 0 && (List.range 16).all (fun x => decide (K.getD x 0 < 16)) &&
  allA.all fun A => (List.range 16).all fun a =>
    let T := fun x => K.getD (lin A x ^^^ a) 0
    fuse K T (T 0) [(0, 0)] 0 (List.range' 1 15)

theorem lin_four (A : List Nat) (x : Nat) :
    lin A x = lin [A.getD 0 0, A.getD 1 0, A.getD 2 0, A.getD 3 0] x := by
  simp [lin]

theorem mem_allA (A : List Nat) (hA : Invertible A) :
    [A.getD 0 0, A.getD 1 0, A.getD 2 0, A.getD 3 0] ∈ allA := by
  have h := hA.1
  have b0 := h 0; have b1 := h 1; have b2 := h 2; have b3 := h 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at b0 b1 b2 b3
  simp only [allA, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨_, b0, _, b1, _, b2, _, b3, rfl⟩, ?_, ?_⟩
  · intro i
    match i with
    | 0 => exact b0
    | 1 => exact b1
    | 2 => exact b2
    | 3 => exact b3
  · intro x y hxy
    apply hA.2
    rw [lin_four A x, lin_four A y]
    exact hxy

/-- **Canonical form.** If the check passes, `K` is lexicographically at most
every member `B·K(A·x ⊕ a) ⊕ b` of its class. -/
theorem canon_smallest (K : List Nat) (hc : canonCheck K = true) (Tb : Sbox) (A : List Nat) (a : Nat)
    (B : List Nat) (b : Nat) (he : AffineEquiv Tb K A a B b) : lexLE (first16 K) (first16 Tb) = true := by
  obtain ⟨hA, hB, ha, hb, hTb⟩ := he
  simp only [canonCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨hK0, hK16⟩, hall⟩ := hc
  let A4 := [A.getD 0 0, A.getD 1 0, A.getD 2 0, A.getD 3 0]
  have hf := hall A4 (mem_allA A hA) a ha
  let T := fun x => K.getD (lin A4 x ^^^ a) 0
  have hT : ∀ x, x < 16 → T x < 16 := by
    intro x _
    show K.getD (lin A4 x ^^^ a) 0 < 16
    rw [← lin_four]
    exact hK16 _ (xor_lt16 (lin_lt A hA x) ha)
  have hTb' : ∀ x, x < 16 → Tb.getD x 0 = lin B (T x) ^^^ b := by
    intro x hx
    rw [hTb ⟨x, hx⟩]
    simp only [T, A4, ← lin_four]
  have hrange : List.range 16 = 0 :: List.range' 1 15 := by decide
  unfold first16
  rw [hrange]
  simp only [List.map_cons, lexLE, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rw [hK0, hTb' 0 (by decide)]
  by_cases h0 : 0 < lin B (T 0) ^^^ b
  · exact Or.inl h0
  · right
    have hb' : b = lin B (T 0) := by
      have : lin B (T 0) ^^^ b = 0 := by omega
      apply Nat.eq_of_testBit_eq
      intro i
      have := congrArg (·.testBit i) this
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this
      cases (lin B (T 0)).testBit i <;> cases b.testBit i <;> simp
    refine ⟨by omega, ?_⟩
    have hmap : (List.range' 1 15).map (fun x => Tb.getD x 0) =
        (List.range' 1 15).map (fun x => lin B (T x ^^^ T 0)) := by
      apply List.map_congr_left
      intro x hx
      have : x < 16 := by simp [List.mem_range'] at hx; omega
      rw [hTb' x this, hb', lin_xor]
    rw [hmap]
    apply fuse_sound K T (T 0) B hB hT (hT 0 (by decide)) _ [(0, 0)] 0
    · intro x hx; simp [List.mem_range'] at hx; omega
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; subst he; exact ⟨by decide, lin_zero B⟩
      · intro w hw; exact ⟨(0, 0), by simp, by simp at hw; omega⟩
    · exact hf

end Ternlog.Classes
