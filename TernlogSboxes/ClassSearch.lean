import TernlogSboxes.MinSearch

/-!
# Gate-count search for a whole affine class

For a class the outputs are not fixed: any member `g ∘ C ∘ f` counts. After
renaming the rows by `f⁻¹` (see `ClassReduce.lean`), a program for a member
starts from four affine tables and must reach tables that agree with
components `u·C` up to complement and that tell all 16 rows apart. `csearch`
decides whether that is possible within `G` gates, with the prunings of
`psearch`.

The budget bound needs no linear algebra: the present component tables split
the 16 rows into blocks of rows they do not tell apart, one more table at
most doubles the number of blocks, and the goal is 16 blocks.
-/

namespace Ternlog.Min

/-! ## Blocks of rows -/

/-- Row `t`'s bits in the tables of `R`, as a number. -/
def sigN (R : List Tbl) (t : Nat) : Nat :=
  R.foldr (fun T acc => 2 * acc + (if T.getLsbD t then 1 else 0)) 0

theorem sigN_eq_iff (R : List Tbl) (t t' : Nat) :
    sigN R t = sigN R t' ↔ ∀ T ∈ R, T.getLsbD t = T.getLsbD t' := by
  induction R with
  | nil => simp [sigN]
  | cons T R ih =>
    simp only [sigN, List.foldr_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [← ih]
    cases T.getLsbD t <;> cases T.getLsbD t' <;> simp <;> omega

/-- `t` is the first row of its block. -/
def isRep (R : List Tbl) (t : Nat) : Bool := (List.range t).all fun t' => sigN R t' != sigN R t

def reps (R : List Tbl) : List Nat := (List.range 16).filter (isRep R)

/-- Number of blocks of rows that `R` does not tell apart. -/
def blocks (R : List Tbl) : Nat := (reps R).length

/-- The tables of `F` tell all 16 rows apart. -/
def Sep (F : List Tbl) : Prop :=
  ∀ t t' : Nat, t < 16 → t' < 16 → t ≠ t' → ∃ T ∈ F, T.getLsbD t ≠ T.getLsbD t'

theorem Sep.mono {F F' : List Tbl} (h : Sep F) (hs : ∀ T ∈ F, T ∈ F') : Sep F' := by
  intro t t' ht ht' hne
  obtain ⟨T, hT, hd⟩ := h t t' ht ht' hne
  exact ⟨T, hs T hT, hd⟩

theorem exists_rep_aux (R : List Tbl) :
    ∀ n t, t < n → t < 16 → ∃ r ∈ reps R, sigN R r = sigN R t := by
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t htn ht
    by_cases hr : isRep R t = true
    · exact ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht, hr⟩, rfl⟩
    · have : ∃ t', t' < t ∧ sigN R t' = sigN R t := by
        apply Classical.byContradiction; intro hn
        apply hr
        simp only [isRep, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
        intro t' ht' he; exact hn ⟨t', ht', he⟩
      obtain ⟨t', ht', heq⟩ := this
      obtain ⟨r, hr, hrs⟩ := ih t' (by omega) (by omega)
      exact ⟨r, hr, hrs.trans heq⟩

theorem exists_rep (R : List Tbl) (t : Nat) (ht : t < 16) : ∃ r ∈ reps R, sigN R r = sigN R t :=
  exists_rep_aux R (t + 1) t (by omega) ht

theorem rep_unique (R : List Tbl) (t1 t2 : Nat) (h1 : t1 ∈ reps R) (h2 : t2 ∈ reps R)
    (hs : sigN R t1 = sigN R t2) : t1 = t2 := by
  simp only [reps, List.mem_filter, List.mem_range, isRep, List.all_eq_true, bne_iff_ne,
    ne_eq] at h1 h2
  rcases Nat.lt_trichotomy t1 t2 with h | h | h
  · exact absurd hs (h2.2 t1 h)
  · exact h
  · exact absurd hs.symm (h1.2 t2 h)

theorem length_pairsBool {α : Type} (l : List α) :
    (l.flatMap fun s => [(s, false), (s, true)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega

/-- One more table at most doubles the number of blocks. -/
theorem blocks_cons (T : Tbl) (R : List Tbl) : blocks (T :: R) ≤ 2 * blocks R := by
  unfold blocks
  have h2 : 2 * (reps R).length =
      (((reps R).map (sigN R)).flatMap fun s => [(s, false), (s, true)]).length := by
    rw [length_pairsBool, List.length_map]
  rw [h2]
  have hnd : ((reps (T :: R)).map fun t => (sigN R t, T.getLsbD t)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem
      (S := fun a b => (sigN R a, T.getLsbD a) ≠ (sigN R b, T.getLsbD b))
      (fun {t1 t2} h1 h2 hne heq => hne ?_) (List.Pairwise.filter _ List.nodup_range)
    simp only [Prod.mk.injEq] at heq
    apply rep_unique (T :: R) t1 t2 h1 h2
    rw [sigN_eq_iff] at heq ⊢
    intro U hU
    simp only [List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact heq.2
    · exact heq.1 U hU
  rw [← List.length_map (f := fun t => (sigN R t, T.getLsbD t))]
  apply List.Nodup.length_le_of_subset hnd
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have ht16 : t < 16 := List.mem_range.mp (List.mem_filter.mp ht).1
  obtain ⟨r, hr, hrs⟩ := exists_rep R t ht16
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false]
  refine ⟨sigN R t, ⟨r, hr, hrs⟩, ?_⟩
  cases T.getLsbD t <;> simp

theorem blocks_append (Z R : List Tbl) : blocks (Z ++ R) ≤ 2 ^ Z.length * blocks R := by
  induction Z with
  | nil => simp
  | cons T Z ih =>
    have := blocks_cons T (Z ++ R)
    simp only [List.cons_append, List.length_cons, Nat.pow_succ]
    calc blocks (T :: (Z ++ R)) ≤ 2 * blocks (Z ++ R) := this
      _ ≤ 2 * (2 ^ Z.length * blocks R) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ Z.length * 2 * blocks R := by rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem blocks_sep (R : List Tbl) (h : Sep R) : blocks R = 16 := by
  unfold blocks reps
  rw [List.filter_eq_self.mpr]
  · simp
  intro t ht
  simp only [isRep, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
  intro t' ht'
  rw [sigN_eq_iff]
  intro hall
  obtain ⟨T, hT, hd⟩ := h t' t (by have := List.mem_range.mp ht; omega) (List.mem_range.mp ht) (by omega)
  exact hd (hall T hT)

/-- Gates still needed with `b` blocks. -/
def needOf (b : Nat) : Nat :=
  if 16 ≤ b then 0 else if 8 ≤ b then 1 else if 4 ≤ b then 2 else if 2 ≤ b then 3 else 4

theorem needOf_le (b k : Nat) (h : 16 ≤ 2 ^ k * b) : needOf b ≤ k := by
  unfold needOf
  match k with
  | 0 => simp at h; split <;> omega
  | 1 => simp at h; split <;> (try split) <;> omega
  | 2 => simp at h; split <;> (try split) <;> (try split) <;> omega
  | 3 => simp at h; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  | k + 4 => split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Separation reached from `R` and `Z` needs `needOf (blocks R)` of `Z`. -/
theorem need_le (R Z F : List Tbl) (hF : Sep F) (hs : ∀ T ∈ F, T ∈ R ∨ T ∈ Z) :
    needOf (blocks R) ≤ Z.length := by
  apply needOf_le
  have h16 := blocks_sep (Z ++ R) (hF.mono fun T hT => by
    rcases hs T hT with h | h <;> simp [h])
  have := blocks_append Z R
  omega

/-! ## Candidates (shared with `psearch`) -/

/-- The canonical form of a value of the program that is computable now passes
the candidate filter. -/
theorem canon_mem_cands (L : List (Nat × Tbl)) (W vs : List Tbl) (hW : 3 ≤ W.length)
    (hI : OrderInv L W vs) (v : Tbl) (hv : v ∈ vs) (hvA : Avail W v) (hcW : canon v ∉ W) :
    canon v ∈ dedup (candsF L W) := by
  have hcv := canon_agree v
  have hcA : Avail W (canon v) := by
    rcases hcv with h | h
    · rw [h]; exact hvA
    · rw [h]; exact hvA.compl
  apply mem_dedup
  obtain ⟨t, ht, hf⟩ := avail_triple W (canon v) hW hcA
  obtain ⟨imm, himm⟩ := tern_complete _ _ _ _ hf
  obtain ⟨pre', rest, hWsplit, hp⟩ := mem_triples_split W t ht
  rw [hWsplit]
  apply mem_candsF L (canon v) t.1 t.2.1 t.2.2 pre' rest hp
  rw [← himm]
  apply mem_candsTriple
  rw [himm]
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨canon_lt v, ?_⟩
  intro e he
  by_cases hm : rest.length + 1 ≤ e.1
  · right
    obtain ⟨he1, he2, he3⟩ := hI e he
    have hsub : ∀ u ∈ t.1 :: rest, u ∈ W.drop (W.length - e.1) := by
      rw [hWsplit]
      exact drop_suffix pre' (t.1 :: rest) e.1 (by simpa using hm) (by rw [← hWsplit]; exact he1)
    obtain ⟨hb, hc⟩ := mem_pairs rest _ _ hp
    have hA' : Avail (W.drop (W.length - e.1)) (canon v) :=
      ⟨t.1, t.2.1, t.2.2, Or.inl (hsub _ (by simp)), Or.inl (hsub _ (by simp [hb])),
        Or.inl (hsub _ (by simp [hc])), hf⟩
    have hAv : Avail (W.drop (W.length - e.1)) v := by
      rcases hcv with h | h
      · rw [h] at hA'; exact hA'
      · rw [h] at hA'; simpa [not_not16] using hA'.compl
    have hle := he3 v hv hAv
    have hne : canon v ≠ e.2 := fun h => hcW (h ▸ he2)
    have hne' : (canon v).toNat ≠ e.2.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    omega
  · left; exact hm

/-! ## The class search -/

/-- Can tables of `C` that tell all rows apart be reached from `W` (newest
first) with at most `G` more gates, under the order constraints `L`? -/
def csearch (C : List Tbl) : Nat → List Tbl → List (Nat × Tbl) → Bool
  | G, W, L =>
    let b := blocks (W.filter fun w => C.contains w)
    if 16 ≤ b then true else
    match G with
    | 0 => false
    | G + 1 =>
      if G + 1 < needOf b then false
      else if G + 1 == needOf b then
        -- no gate to spare: every remaining value must be a table of `C`
        C.any fun h => addableF h W && !W.contains h && !W.contains (~~~h) &&
          csearch C G (h :: W) ((W.length, h) :: L)
      else (dedup (candsF L W)).any fun h =>
        !W.contains h && !W.contains (~~~h) && csearch C G (h :: W) ((W.length, h) :: L)

/-- Every value has its top bit clear. -/
def Canon (W : List Tbl) : Prop := ∀ w ∈ W, w.toNat < 32768

theorem canon_of_canon {v : Tbl} (h : v.toNat < 32768) : canon v = v := by
  unfold canon; simp [h]

theorem compl_not_canon {v : Tbl} (h : v.toNat < 32768) : ¬ (~~~v).toNat < 32768 := by
  rw [toNat_not16]; omega

/-- **Completeness of the class search.** -/
theorem csearch_complete (C : List Tbl) (hC : Canon C) :
    ∀ (G : Nat) (W : List Tbl) (L : List (Nat × Tbl)) (vs : List Tbl), 3 ≤ W.length → Canon W →
      vs.length ≤ G → Valid W vs →
      (∃ F, Sep F ∧ ∀ T ∈ F, T ∈ C ∧ (T ∈ W ∨ T ∈ vs)) →
      OrderInv L W vs → csearch C G W L = true := by
  intro G
  induction G with
  | zero =>
    intro W L vs _ _ hlen _ ⟨F, hF, hFC⟩ _
    have : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have hb : blocks (W.filter fun w => C.contains w) = 16 := by
      apply blocks_sep
      apply hF.mono
      intro T hT
      obtain ⟨hTC, hTW⟩ := hFC T hT
      simp only [List.not_mem_nil, or_false] at hTW
      exact List.mem_filter.mpr ⟨hTW, by simpa using hTC⟩
    unfold csearch
    simp only [hb]
    rfl
  | succ G ih =>
    intro W L vs hW hWc hlen hv ⟨F, hF, hFC⟩ hI
    unfold csearch
    simp only
    split
    · rfl
    rename_i hb16
    -- drop the values already present up to complement
    obtain ⟨vs', hvs'⟩ : ∃ l, l = vs.filter fun v => !(W.contains v || W.contains (~~~v)) := ⟨_, rfl⟩
    have hvs'sub : ∀ v ∈ vs', v ∈ vs := fun v hv => (List.mem_filter.mp (hvs' ▸ hv)).1
    have hvs'new : ∀ v ∈ vs', v ∉ W ∧ ~~~v ∉ W := by
      intro v hv
      have := (List.mem_filter.mp (hvs' ▸ hv)).2
      simpa using this
    have hv' : Valid W vs' := hvs' ▸ Valid.filter_new W vs W (fun k hk => hk) hv
    -- the separating tables are in W or in vs'
    have hF' : ∀ T ∈ F, T ∈ (W.filter fun w => C.contains w) ∨ T ∈ vs' := by
      intro T hT
      obtain ⟨hTC, hTW⟩ := hFC T hT
      by_cases hTW' : T ∈ W
      · exact Or.inl (List.mem_filter.mpr ⟨hTW', by simpa using hTC⟩)
      · right
        rw [hvs']
        refine List.mem_filter.mpr ⟨hTW.resolve_left hTW', ?_⟩
        have hc : ~~~T ∉ W := fun hm => compl_not_canon (hC T hTC) (hWc _ hm)
        simp [hTW', hc]
    -- only the values of vs' that are tables of C count toward the blocks
    let Z := vs'.filter fun v => C.contains v
    have hneed : needOf (blocks (W.filter fun w => C.contains w)) ≤ Z.length := by
      apply need_le _ Z F hF
      intro T hT
      rcases hF' T hT with h | h
      · exact Or.inl h
      · right; exact List.mem_filter.mpr ⟨h, by simpa using (hFC T hT).1⟩
    have hZle : Z.length ≤ vs'.length := List.length_filter_le _ _
    have hvs'le : vs'.length ≤ vs.length := hvs' ▸ List.length_filter_le _ _
    rw [ite_eq_right (by omega)]
    -- vs' is not empty: otherwise W alone would separate
    have hne : vs' ≠ [] := by
      intro h0
      apply hb16
      have := blocks_sep (W.filter fun w => C.contains w) (hF.mono fun T hT => by
        rcases hF' T hT with h | h
        · exact h
        · rw [h0] at h; simp at h)
      omega
    obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
    have hex : ∃ x ∈ vs', Avail W x := ⟨x, by simp [hxs], by rw [hxs] at hv'; exact hv'.1⟩
    obtain ⟨v, hvmem, hvA, hvmax⟩ := exists_max (fun x => (canon x).toNat) (Avail W) vs' hex
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hvmem
    have hrest : ∀ u ∈ pre ++ post, u ∈ vs' := by
      intro u hu; rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hu ⊢
      rcases hu with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hlen' : (pre ++ post).length + 1 = vs'.length := by rw [hsplit]; simp; omega
    have hnew := hvs'new v hvmem
    -- the child state after adding value h (= v up to complement)
    have child : ∀ h : Tbl, Agree v h → h.toNat < 32768 →
        csearch C G (h :: W) ((W.length, h) :: L) = true := by
      intro h hag hcan
      have hvalid : Valid (h :: W) (pre ++ post) := by
        rw [hsplit] at hv'
        apply Valid.cmono _ (W ++ [v])
        · intro u hu
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hu)
          · rcases hag with e | e
            · left; rw [e]; simp
            · right; rw [e]; simp
        · exact Valid.remove pre W v post hv'
      have hhc : canon v = h := by
        rcases hag with e | e
        · subst e; exact canon_of_canon hcan
        · subst e; rw [← canon_compl, canon_of_canon hcan]
      apply ih (h :: W) ((W.length, h) :: L) (pre ++ post) (by simp; omega)
        (by intro w hw; simp only [List.mem_cons] at hw; rcases hw with rfl | hw
            · exact hcan
            · exact hWc w hw)
        (by omega) hvalid
      · refine ⟨F, hF, fun T hT => ⟨(hFC T hT).1, ?_⟩⟩
        rcases hF' T hT with h1 | h1
        · left; exact List.mem_cons_of_mem _ (List.mem_filter.mp h1).1
        · rw [hsplit] at h1
          simp only [List.mem_append, List.mem_cons] at h1
          rcases h1 with h1 | rfl | h1
          · right; simp [h1]
          · left
            have hTc := hC T (hFC T hT).1
            rcases hag with e | e
            · rw [e]; simp
            · exact absurd (e ▸ hcan) (compl_not_canon hTc)
          · right; simp [h1]
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · refine ⟨by simp, by simp, ?_⟩
          intro u hu hA
          have : (h :: W).drop ((h :: W).length - W.length) = W := by simp
          rw [this] at hA
          rw [← hhc]
          exact hvmax u (hrest u hu) hA
        · exact hI.cons h (fun u hu => hvs'sub u (hrest u hu)) e he
    split
    · -- no gate to spare: v is a table of C
      rename_i hk
      have hZall : Z.length = vs'.length := by
        have := Nat.eq_of_beq_eq_true hk; omega
      have hvC : C.contains v = true := by
        have := (List.length_filter_eq_length_iff.mp hZall) v hvmem
        simpa using this
      have hvc : v.toNat < 32768 := hC v (by simpa using hvC)
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨v, by simpa using hvC, ⟨⟨⟨addableF_complete W v hW hvA, ?_⟩, ?_⟩, ?_⟩⟩
      · simpa using hnew.1
      · simpa using hnew.2
      · exact child v (Or.inl rfl) hvc
    · -- try canon v among all candidates
      have hcW : canon v ∉ W := by
        rcases canon_agree v with h | h
        · rw [h]; exact hnew.1
        · rw [h]; exact hnew.2
      have hccW : ~~~canon v ∉ W := by
        rcases canon_agree v with h | h
        · rw [h]; exact hnew.2
        · rw [h, not_not16]; exact hnew.1
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨canon v, canon_mem_cands L W vs hW hI v (hvs'sub v hvmem) hvA hcW, ⟨?_, ?_⟩, ?_⟩
      · simpa using hcW
      · simpa using hccW
      · apply child (canon v)
        · rcases canon_agree v with h | h
          · left; exact h
          · right; exact h
        · exact canon_lt v

end Ternlog.Min
