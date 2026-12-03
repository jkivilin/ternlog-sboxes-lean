import TernlogSboxes.Bitslice
import TernlogSboxes.Lemmas

/-!
# Gate-count lower bounds by exhaustive search

Values are 16-bit truth tables (`BitVec 16`, D.1). For a target list `Y` (the
four output tables of an S-box) the function `search Y G W` decides whether
the targets can be reached from the tables `W` with at most `G` more gates:

* if every target is in `W`: yes;
* if `G` is smaller than the number of missing targets: no;
* if some missing target is a function of three values of `W`: add the first
  such target (one gate) and continue;
* otherwise, if the budget only covers the missing targets: no;
* otherwise try every value `h ∉ W` that is a function of three values of `W`
  as a hidden gate.

`search_complete` proves that if any sequence of at most `G` gates reaches the
targets, the search answers yes. `min_gates` applies this to programs: a
program computing `S` produces such a sequence, so if `search Y G W0 = false`
every program computing `S` has more than `G` gates. Nothing about the search
order, symmetry breaking or normalisation has to be trusted, because the proof
covers every program as defined in `Basic.lean`.
-/

namespace Ternlog.Min

abbrev Tbl := BitVec 16

/-! ## Semantic notions -/

/-- `h` is a function of the tables in `L` (on the 16 rows). -/
def FunOfL (h : Tbl) (L : List Tbl) : Prop :=
  ∀ x y : Fin 16, (∀ v ∈ L, v.getLsbD x = v.getLsbD y) → h.getLsbD x = h.getLsbD y

theorem FunOfL.mono {h : Tbl} {L L' : List Tbl} (hf : FunOfL h L) (hs : ∀ v ∈ L, v ∈ L' ∨ v = 0) :
    FunOfL h L' := by
  intro x y hxy; apply hf; intro v hv
  rcases hs v hv with h' | h'
  · exact hxy v h'
  · subst h'; simp

/-- `h` can be computed by one gate from values in `W` (an operand outside the
nodes computed so far reads 0). -/
def Avail (W : List Tbl) (h : Tbl) : Prop :=
  ∃ a b c : Tbl, (a ∈ W ∨ a = 0) ∧ (b ∈ W ∨ b = 0) ∧ (c ∈ W ∨ c = 0) ∧ FunOfL h [a, b, c]

theorem Avail.mono {W W' : List Tbl} {h : Tbl} (hs : ∀ v ∈ W, v ∈ W') : Avail W h → Avail W' h := by
  rintro ⟨a, b, c, ha, hb, hc, hf⟩
  exact ⟨a, b, c, ha.imp_left (hs a), hb.imp_left (hs b), hc.imp_left (hs c), hf⟩

/-- Each value of `vs` is computable by one gate from `W` and the values before it. -/
def Valid : List Tbl → List Tbl → Prop
  | _, [] => True
  | W, v :: vs => Avail W v ∧ Valid (W ++ [v]) vs

theorem Valid.mono : ∀ (vs W W' : List Tbl), (∀ v ∈ W, v ∈ W') → Valid W vs → Valid W' vs
  | [], _, _, _, _ => trivial
  | v :: vs, W, W', hs, ⟨ha, hv⟩ => by
    refine ⟨ha.mono hs, Valid.mono vs _ _ ?_ hv⟩
    intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu ⊢
    exact hu.imp_left (hs u)

/-- Removing a value from the sequence and adding it to `W` keeps the sequence valid. -/
theorem Valid.remove : ∀ (pre W : List Tbl) (h : Tbl) (post : List Tbl),
    Valid W (pre ++ h :: post) → Valid (W ++ [h]) (pre ++ post)
  | [], _, _, _, hv => hv.2
  | v :: pre, W, h, post, ⟨ha, hv⟩ => by
    have ih := Valid.remove pre (W ++ [v]) h post hv
    refine ⟨ha.mono (fun u hu => by simp [hu]), Valid.mono _ _ _ ?_ ih⟩
    intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu ⊢
    rcases hu with (hu | hu) | hu <;> simp [hu]

theorem Valid.avail_prefix : ∀ (pre W : List Tbl) (h : Tbl) (post : List Tbl),
    Valid W (pre ++ h :: post) → Avail (W ++ pre) h
  | [], W, _, _, hv => by simpa using hv.1
  | v :: pre, W, h, post, ⟨_, hv⟩ => by
    have := Valid.avail_prefix pre (W ++ [v]) h post hv
    simpa using this

/-! ## Triples of distinct positions -/

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ pairs rest

def triples {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: rest => (pairs rest).map (fun p => (a, p.1, p.2)) ++ triples rest

theorem pairs_cover {α : Type} : ∀ (W : List α) (u v : α), 2 ≤ W.length → u ∈ W → v ∈ W →
    ∃ p ∈ pairs W, (u = p.1 ∨ u = p.2) ∧ (v = p.1 ∨ v = p.2)
  | [], _, _, h, _, _ => by simp at h
  | w :: rest, u, v, hlen, hu, hv => by
    simp only [List.mem_cons] at hu hv
    have hr : 1 ≤ rest.length := by simp at hlen; omega
    obtain ⟨r, hrm⟩ : ∃ r, r ∈ rest := by
      cases rest with
      | nil => simp at hr
      | cons r _ => exact ⟨r, by simp⟩
    have mem1 : ∀ z ∈ rest, (w, z) ∈ pairs (w :: rest) := fun z hz =>
      List.mem_append_left _ (List.mem_map_of_mem (f := fun z => (w, z)) hz)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact ⟨(w, r), mem1 r hrm, Or.inl hu, Or.inl hv⟩
    · exact ⟨(w, v), mem1 v hv, Or.inl hu, Or.inr rfl⟩
    · exact ⟨(w, u), mem1 u hu, Or.inr rfl, Or.inl hv⟩
    · by_cases h2 : 2 ≤ rest.length
      · obtain ⟨p, hp, h1⟩ := pairs_cover rest u v h2 hu hv
        exact ⟨p, List.mem_append_right _ hp, h1⟩
      · cases rest with
        | nil => simp at hr
        | cons r' rest' =>
          cases rest' with
          | cons _ _ => simp at h2
          | nil =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
            exact ⟨(w, r'), mem1 r' (by simp), Or.inr hu, Or.inr hv⟩

theorem triples_cover {α : Type} : ∀ (W : List α) (a b c : α), 3 ≤ W.length → a ∈ W → b ∈ W → c ∈ W →
    ∃ t ∈ triples W, (a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) ∧ (b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) ∧
      (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2)
  | [], _, _, _, h, _, _, _ => by simp at h
  | w :: rest, a, b, c, hlen, ha, hb, hc => by
    have hr : 2 ≤ rest.length := by simp at hlen; omega
    obtain ⟨r, hrm⟩ : ∃ r, r ∈ rest := by
      cases rest with
      | nil => simp at hr
      | cons r _ => exact ⟨r, by simp⟩
    have mem1 : ∀ p ∈ pairs rest, (w, p.1, p.2) ∈ triples (w :: rest) := fun p hp =>
      List.mem_append_left _ (List.mem_map_of_mem (f := fun p => (w, p.1, p.2)) hp)
    -- the value standing in for an operand equal to `w`
    have pick : ∀ z, z ∈ w :: rest → ∃ z' ∈ rest, z = w ∨ z = z' := by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with hz | hz
      · exact ⟨r, hrm, Or.inl hz⟩
      · exact ⟨z, hz, Or.inr rfl⟩
    have cov : ∀ (z z' : α) (p : α × α), (z = w ∨ z = z') → (z' = p.1 ∨ z' = p.2) →
        (z = w ∨ z = p.1 ∨ z = p.2) := by
      intro z z' p h1 h2
      rcases h1 with h | h
      · exact Or.inl h
      · subst h; exact Or.inr h2
    by_cases hw : a = w ∨ b = w ∨ c = w
    · obtain ⟨a', ha', ha''⟩ := pick a ha
      obtain ⟨b', hb', hb''⟩ := pick b hb
      obtain ⟨c', hc', hc''⟩ := pick c hc
      rcases hw with hw | hw | hw
      · obtain ⟨p, hp, h1, h2⟩ := pairs_cover rest b' c' hr hb' hc'
        exact ⟨(w, p.1, p.2), mem1 p hp, Or.inl hw, cov b b' p hb'' h1, cov c c' p hc'' h2⟩
      · obtain ⟨p, hp, h1, h2⟩ := pairs_cover rest a' c' hr ha' hc'
        exact ⟨(w, p.1, p.2), mem1 p hp, cov a a' p ha'' h1, Or.inl hw, cov c c' p hc'' h2⟩
      · obtain ⟨p, hp, h1, h2⟩ := pairs_cover rest a' b' hr ha' hb'
        exact ⟨(w, p.1, p.2), mem1 p hp, cov a a' p ha'' h1, cov b b' p hb'' h2, Or.inl hw⟩
    · simp only [not_or] at hw
      have ha' : a ∈ rest := by simp [hw.1] at ha; exact ha
      have hb' : b ∈ rest := by simp [hw.2.1] at hb; exact hb
      have hc' : c ∈ rest := by simp [hw.2.2] at hc; exact hc
      by_cases h3 : 3 ≤ rest.length
      · obtain ⟨t, ht, h1⟩ := triples_cover rest a b c h3 ha' hb' hc'
        exact ⟨t, List.mem_append_right _ ht, h1⟩
      · cases rest with
        | nil => simp at hr
        | cons r1 rest' =>
          cases rest' with
          | nil => simp at hr
          | cons r2 rest'' =>
            cases rest'' with
            | cons _ _ => simp at h3
            | nil =>
              have hp : (r1, r2) ∈ pairs [r1, r2] := by simp [pairs]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb' hc'
              refine ⟨(w, r1, r2), mem1 _ hp, ?_, ?_, ?_⟩
              · exact Or.inr ha'
              · exact Or.inr hb'
              · exact Or.inr hc'

/-! ## Efficient checks and their completeness -/

/-- One gate on tables. -/
abbrev tern (imm : Fin 256) (a b c : Tbl) : Tbl := ternBV imm a b c

/-- `h` is a function of `a, b, c`: every atom is inside `h` or disjoint from it. -/
def funof3 (h a b c : Tbl) : Bool :=
  (List.range 8).all fun p => (h &&& atom p a b c == 0) || (h &&& atom p a b c == atom p a b c)

theorem getLsbD_atom (p : Nat) (a b c : Tbl) (i : Nat) (hi : i < 16) :
    (atom p a b c).getLsbD i =
      ((a.getLsbD i == p.testBit 2) && (b.getLsbD i == p.testBit 1) && (c.getLsbD i == p.testBit 0)) := by
  simp only [atom, BitVec.getLsbD_and]
  split <;> split <;> split <;> simp [hi] <;>
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> simp_all

theorem getLsbD_zero16 (j : Nat) : (0 : Tbl).getLsbD j = false := by simp

theorem funof3_complete (h a b c : Tbl) (hf : FunOfL h [a, b, c]) : funof3 h a b c = true := by
  simp only [funof3, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro p _
  by_cases hx : ∃ x : Fin 16, (atom p a b c).getLsbD x = true ∧ h.getLsbD x = true
  · obtain ⟨x, hxa, hxh⟩ := hx
    right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    cases hm : (atom p a b c).getLsbD i
    · simp
    · simp only [Bool.and_true]
      rw [← hxh]
      apply hf ⟨i, hi⟩ x
      rw [getLsbD_atom _ _ _ _ _ hi] at hm
      rw [getLsbD_atom _ _ _ _ _ x.isLt] at hxa
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [Bool.and_eq_true, beq_iff_eq] at hm hxa
      exact ⟨hm.1.1.trans hxa.1.1.symm, hm.1.2.trans hxa.1.2.symm, hm.2.trans hxa.2.symm⟩
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, getLsbD_zero16]
    cases hm : (atom p a b c).getLsbD i
    · simp
    · cases hh : h.getLsbD i
      · rfl
      · exact absurd ⟨⟨i, hi⟩, hm, hh⟩ hx

/-- An 8-bit `imm` from its bits. -/
def mk8 (b : Nat → Bool) : Fin 256 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) + (if b 3 then 8 else 0) +
   (if b 4 then 16 else 0) + (if b 5 then 32 else 0) + (if b 6 then 64 else 0) + (if b 7 then 128 else 0),
   by split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega⟩

private theorem mk8_testBit_aux : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (p : Fin 8),
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
     (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) +
     (if b7 then 128 else 0) : Nat).testBit p = [b0, b1, b2, b3, b4, b5, b6, b7].getD p false := by
  decide

theorem mk8_testBit (b : Nat → Bool) (p : Nat) (hp : p < 8) : (mk8 b).val.testBit p = b p := by
  have := mk8_testBit_aux (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) ⟨p, hp⟩
  simp only [mk8]
  rw [this]
  match p, hp with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

/-- Index of a row's operand bits in `imm`. -/
def idx (a b c : Bool) : Nat := (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)

theorem idx_bits : ∀ a b c : Bool, idx a b c < 8 ∧ (idx a b c).testBit 2 = a ∧
    (idx a b c).testBit 1 = b ∧ (idx a b c).testBit 0 = c := by decide

/-- A function of `a, b, c` is one gate on `a, b, c`. -/
theorem tern_complete (h a b c : Tbl) (hf : FunOfL h [a, b, c]) : ∃ imm : Fin 256, tern imm a b c = h := by
  refine ⟨mk8 fun p => h &&& atom p a b c != 0, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [tern, getLsbD_ternBV _ _ _ _ _ hi]
  have hidx := idx_bits (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)
  have hg : gate (mk8 fun p => h &&& atom p a b c != 0) (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) =
      (h &&& atom (idx (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)) a b c != 0) := by
    show (mk8 _).val.testBit (idx _ _ _) = _
    rw [mk8_testBit _ _ hidx.1]
  rw [hg]
  -- row i lies in its own atom
  have hin : (atom (idx (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)) a b c).getLsbD i = true := by
    rw [getLsbD_atom _ _ _ _ _ hi, hidx.2.1, hidx.2.2.1, hidx.2.2.2]; simp
  cases hh : h.getLsbD i
  · -- every row of the atom has h = 0
    simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, getLsbD_zero16]
    cases hm : (atom (idx (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)) a b c).getLsbD j
    · simp
    · rw [getLsbD_atom _ _ _ _ _ hj, hidx.2.1, hidx.2.2.1, hidx.2.2.2] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      have := hf ⟨j, hj⟩ ⟨i, hi⟩ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hm.1.1, hm.1.2, hm.2⟩)
      simp only at this; rw [this, hh]; rfl
  · simp only [bne_iff_ne, ne_eq]
    intro hz
    have := congrArg (fun v : Tbl => v.getLsbD i) hz
    simp [BitVec.getLsbD_and, hh, hin] at this

/-- Some missing target is a function of three values of `W`. -/
def addable (W : List Tbl) (y : Tbl) : Bool :=
  (triples W).any fun t => funof3 y t.1 t.2.1 t.2.2

/-- All one-gate values over three distinct positions of `W`. -/
def cands (W : List Tbl) : List Tbl :=
  (triples W).flatMap fun t => (List.finRange 256).map fun imm => tern imm t.1 t.2.1 t.2.2

theorem avail_triple (W : List Tbl) (h : Tbl) (hW : 3 ≤ W.length) (ha : Avail W h) :
    ∃ t ∈ triples W, FunOfL h [t.1, t.2.1, t.2.2] := by
  obtain ⟨a, b, c, ha, hb, hc, hf⟩ := ha
  obtain ⟨w, hw⟩ : ∃ w, w ∈ W := by
    cases W with
    | nil => simp at hW
    | cons w _ => exact ⟨w, by simp⟩
  have sub : ∀ z : Tbl, (z ∈ W ∨ z = 0) → ∃ z', z' ∈ W ∧ (z = z' ∨ z = 0) := by
    intro z hz
    rcases hz with hz | hz
    · exact ⟨z, hz, Or.inl rfl⟩
    · exact ⟨w, hw, Or.inr hz⟩
  obtain ⟨a', ha', ha''⟩ := sub a ha
  obtain ⟨b', hb', hb''⟩ := sub b hb
  obtain ⟨c', hc', hc''⟩ := sub c hc
  obtain ⟨t, ht, h1, h2, h3⟩ := triples_cover W a' b' c' hW ha' hb' hc'
  refine ⟨t, ht, hf.mono ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · rcases ha'' with rfl | h0
    · left; rcases h1 with h | h | h <;> simp [h]
    · exact Or.inr h0
  · rcases hb'' with rfl | h0
    · left; rcases h2 with h | h | h <;> simp [h]
    · exact Or.inr h0
  · rcases hc'' with rfl | h0
    · left; rcases h3 with h | h | h <;> simp [h]
    · exact Or.inr h0

theorem addable_complete (W : List Tbl) (y : Tbl) (hW : 3 ≤ W.length) (ha : Avail W y) :
    addable W y = true := by
  obtain ⟨t, ht, hf⟩ := avail_triple W y hW ha
  simp only [addable, List.any_eq_true]
  exact ⟨t, ht, funof3_complete _ _ _ _ hf⟩

theorem cands_complete (W : List Tbl) (h : Tbl) (hW : 3 ≤ W.length) (ha : Avail W h) :
    h ∈ cands W := by
  obtain ⟨t, ht, hf⟩ := avail_triple W h hW ha
  obtain ⟨imm, himm⟩ := tern_complete _ _ _ _ hf
  simp only [cands, List.mem_flatMap, List.mem_map]
  exact ⟨t, ht, imm, List.mem_finRange imm, himm⟩

/-! ## The search -/

/-- Targets not yet in `W`. -/
def missing (Y W : List Tbl) : List Tbl := Y.filter fun y => !W.contains y

/-- Can the targets `Y` be reached from `W` with at most `G` more gates? -/
def search (Y : List Tbl) : Nat → List Tbl → Bool
  | G, W =>
    let M := missing Y W
    if M.isEmpty then true else
    match G with
    | 0 => false
    | G + 1 =>
      if G + 1 < M.length then false else
      match M.find? (fun y => addable W y) with
      | some y => search Y G (W ++ [y])
      | none =>
        if G + 1 == M.length then false
        else (cands W).any fun h => !W.contains h && search Y G (W ++ [h])

theorem mem_missing {Y W : List Tbl} {y : Tbl} : y ∈ missing Y W ↔ y ∈ Y ∧ y ∉ W := by
  simp [missing]

/-- The first value of `vs` not in `W`, with everything before it in `W`. -/
theorem first_new (W : List Tbl) : ∀ (vs : List Tbl), (∃ v ∈ vs, v ∉ W) →
    ∃ pre h post, vs = pre ++ h :: post ∧ h ∉ W ∧ ∀ u ∈ pre, u ∈ W
  | [], ⟨_, hv, _⟩ => by simp at hv
  | v :: vs, hex => by
    by_cases hv : v ∈ W
    · have : ∃ u ∈ vs, u ∉ W := by
        obtain ⟨u, hu, hnu⟩ := hex
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact absurd hv hnu
        · exact ⟨u, hu, hnu⟩
      obtain ⟨pre, h, post, rfl, hh, hpre⟩ := first_new W vs this
      exact ⟨v :: pre, h, post, rfl, hh, by simp only [List.mem_cons]; rintro u (rfl | hu) <;> simp_all⟩
    · exact ⟨[], v, vs, rfl, hv, by simp⟩

/-- **Completeness of the search.** If a valid sequence of at most `G` values
reaches every target, the search answers yes. -/
theorem search_complete (Y : List Tbl) (hY : Y.Nodup) :
    ∀ (G : Nat) (W vs : List Tbl), 3 ≤ W.length → vs.length ≤ G → Valid W vs →
      (∀ y ∈ Y, y ∈ W ∨ y ∈ vs) → search Y G W = true := by
  intro G
  induction G with
  | zero =>
    intro W vs _ hlen _ hcov
    have : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold search
    have : (missing Y W).isEmpty = true := by
      simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_missing]
      intro y ⟨hy, hn⟩; simpa [hn] using hcov y hy
    simp [this]
  | succ G ih =>
    intro W vs hW hlen hv hcov
    unfold search
    simp only
    split
    · rfl
    rename_i hne
    -- missing targets all occur in vs, and are distinct
    have hMnodup : (missing Y W).Nodup := List.Pairwise.filter _ hY
    have hMsub : ∀ y ∈ missing Y W, y ∈ vs := by
      intro y hy
      rw [mem_missing] at hy
      exact (hcov y hy.1).resolve_left hy.2
    have hMlen : (missing Y W).length ≤ vs.length := List.Nodup.length_le_of_subset hMnodup hMsub
    rw [ite_eq_right (by omega)]
    split
    · -- a missing target is computable now: take it out of vs
      rename_i y hfind
      have hyM := List.mem_of_find?_eq_some hfind
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hMsub y hyM)
      subst hsplit
      apply ih (W ++ [y]) (pre ++ post) (by simp; omega) (by simp at hlen ⊢; omega)
        (Valid.remove pre W y post hv)
      intro y' hy'
      rcases hcov y' hy' with h | h
      · left; simp [h]
      · simp only [List.mem_append, List.mem_cons] at h
        rcases h with h | rfl | h
        · right; simp [h]
        · left; simp
        · right; simp [h]
    · rename_i hfind
      -- the first new value of vs is computable from W; it is not a target
      have hex : ∃ v ∈ vs, v ∉ W := by
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hne)
        exact ⟨y, hMsub y hy, (mem_missing.mp hy).2⟩
      obtain ⟨pre, h, post, rfl, hhW, hpre⟩ := first_new W vs hex
      have havail : Avail W h :=
        (Valid.avail_prefix pre W h post hv).mono (by
          intro u hu; simp only [List.mem_append] at hu; rcases hu with hu | hu
          · exact hu
          · exact hpre u hu)
      have hnotY : h ∉ missing Y W := by
        intro hM
        rw [List.find?_eq_none] at hfind
        exact hfind h hM (addable_complete W h hW havail)
      have hMlen' : (missing Y W).length ≤ (pre ++ post).length := by
        apply List.Nodup.length_le_of_subset hMnodup
        intro y hy
        have := hMsub y hy
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h1 | rfl | h1
        · exact Or.inl h1
        · exact absurd hy hnotY
        · exact Or.inr h1
      simp only [List.length_append, List.length_cons] at hlen hMlen'
      rw [ite_eq_right (by simp; omega)]
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨h, cands_complete W h hW havail, ?_, ?_⟩
      · simpa using hhW
      · apply ih (W ++ [h]) (pre ++ post) (by simp; omega) (by simp; omega)
          (Valid.remove pre W h post hv)
        intro y' hy'
        rcases hcov y' hy' with h1 | h1
        · left; simp [h1]
        · simp only [List.mem_append, List.mem_cons] at h1
          rcases h1 with h1 | rfl | h1
          · right; simp [h1]
          · left; simp
          · right; simp [h1]

/-! ## From programs to sequences -/

/-- The inputs of D.1 as tables. -/
def W0 : List Tbl := [0xaaaa, 0xcccc, 0xf0f0, 0xff00]

theorem getD_mem_or {α : Type} (l : List α) (n : Nat) (d : α) : l.getD n d ∈ l ∨ l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[n]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h

/-- The gate values of any program form a valid sequence. -/
theorem valid_evalNodes : ∀ (gs : List Gate) (acc : List Tbl),
    Valid acc ((evalNodes ternBV 0 gs acc).drop acc.length)
  | [], acc => by simp [evalNodes, Valid]
  | g :: gs, acc => by
    simp only [evalNodes]
    generalize hv : ternBV g.imm (acc.getD g.a 0) (acc.getD g.b 0) (acc.getD g.c 0) = v
    have htake := take_evalNodes ternBV (0 : Tbl) gs (acc ++ [v])
    have hsplit := List.take_append_drop (acc ++ [v]).length (evalNodes ternBV 0 gs (acc ++ [v]))
    rw [htake] at hsplit
    rw [← hsplit, List.append_assoc, List.drop_left]
    refine ⟨?_, valid_evalNodes gs (acc ++ [v])⟩
    refine ⟨acc.getD g.a 0, acc.getD g.b 0, acc.getD g.c 0, getD_mem_or _ _ _, getD_mem_or _ _ _,
      getD_mem_or _ _ _, ?_⟩
    intro x y hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hxy
    subst hv
    rw [getLsbD_ternBV _ _ _ _ _ x.isLt, getLsbD_ternBV _ _ _ _ _ y.isLt, hxy.1, hxy.2.1, hxy.2.2]

/-- The output tables of an S-box: bit `t` of table `j` is bit `j` of `S(t)`. -/
def colTables (S : Sbox) : List Tbl :=
  (List.range 4).map fun j => BitVec.ofNat 16
    ((List.range 16).foldr (fun t acc => acc * 2 + (if (S.getD t 0).testBit j then 1 else 0)) 0)

/-- Side conditions on the targets, checked per S-box. -/
def TargetsOK (S : Sbox) : Prop :=
  (colTables S).length = 4 ∧ (colTables S).Nodup ∧ (∀ j : Fin 4, ((colTables S).getD j 0).toNat ≠ 0) ∧
    ∀ j : Fin 4, ∀ t : Fin 16, ((colTables S).getD j 0).getLsbD t = (S.getD t 0).testBit j

instance (S : Sbox) : Decidable (TargetsOK S) := by unfold TargetsOK; infer_instance

/-- The gate values of a program computing `S` form a valid sequence that reaches
every output table. -/
theorem program_values (S : Sbox) (hS : TargetsOK S) (p : Prog) (h : Computes p S) :
    ∃ vs : List Tbl, vs.length = p.gates.length ∧ Valid W0 vs ∧
      ∀ y ∈ colTables S, y ∈ W0 ∨ y ∈ vs := by
  obtain ⟨hlen4, _, hne0, hbits⟩ := hS
  have hsplit := List.take_append_drop W0.length (evalNodes ternBV (0 : Tbl) p.gates W0)
  rw [take_evalNodes] at hsplit
  refine ⟨(evalNodes ternBV (0 : Tbl) p.gates W0).drop W0.length, by simp [length_evalNodes, W0],
    valid_evalNodes p.gates W0, ?_⟩
  intro y hy
  obtain ⟨j, hj, rfl⟩ : ∃ j, ∃ hj : j < (colTables S).length, (colTables S)[j] = y :=
    List.mem_iff_getElem.mp hy
  -- target j is the table of output node j
  have hget : (colTables S).getD j 0 = (colTables S)[j] := by
    simp [List.getD_eq_getElem?_getD, hj]
  have heq : (colTables S)[j] = outBV p (0xaaaa : BitVec 16) 0xcccc 0xf0f0 0xff00 j := by
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    have hb := hbits ⟨j, by omega⟩ ⟨t, ht⟩
    have ho := truthTable p S h ⟨j, by omega⟩ ⟨t, ht⟩
    rw [← hget]
    exact hb.trans ho.symm
  have hne : (colTables S)[j] ≠ 0 := fun h0 => hne0 ⟨j, by omega⟩ (by
    show ((colTables S).getD j 0).toNat = 0
    rw [hget, h0]; rfl)
  rw [heq] at hne ⊢
  have hval : outBV p (0xaaaa : BitVec 16) 0xcccc 0xf0f0 0xff00 j =
      (evalNodes ternBV (0 : Tbl) p.gates W0).getD (p.outs.getD j 0) 0 := rfl
  rw [hval] at hne ⊢
  have hmem := getD_mem_or (evalNodes ternBV (0 : Tbl) p.gates W0) (p.outs.getD j 0) 0
  generalize (evalNodes ternBV (0 : Tbl) p.gates W0).getD (p.outs.getD j 0) 0 = v at hne hmem ⊢
  rcases hmem with hm | hm
  · rw [← hsplit] at hm
    exact List.mem_append.mp hm
  · exact absurd hm hne

/-- **Gate-count lower bound.** If the search finds nothing within `G` gates,
every program computing `S` has more than `G` gates. -/
theorem min_gates (S : Sbox) (G : Nat) (hS : TargetsOK S) (hs : search (colTables S) G W0 = false)
    (p : Prog) (h : Computes p S) : G < p.gates.length := by
  obtain ⟨vs, hlen, hv, hcov⟩ := program_values S hS p h
  apply Nat.lt_of_not_le
  intro hle
  have := search_complete (colTables S) hS.2.1 G W0 vs (by decide) (by omega) hv hcov
  rw [hs] at this; exact Bool.false_ne_true this

end Ternlog.Min
