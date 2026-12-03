import Std.Data.HashSet
import TernlogSboxes.MinGates

/-!
# A pruned gate-count search

`search` in `MinGates.lean` is too slow for 7 gates (three hidden gates). `psearch`
decides the same question with three prunings, each covered by the completeness
proof `psearch_complete`:

* **Complement.** A gate value and its complement are interchangeable as operands,
  and a hidden gate is never a target or a target's complement. Only hidden values
  with the top bit clear are tried, and none whose complement is already present.
* **Order.** Hidden gates that could be computed earlier are tried in decreasing
  order: a hidden value that was already computable when an earlier hidden value
  `h'` was chosen must be smaller than `h'`. The proof picks, at each branch, the
  largest value of the program that is computable there.
* **Duplicates.** Candidates are deduplicated before branching.

`W` is kept newest first, so the values present when an earlier hidden gate was
chosen are a suffix of `W`; a constraint `(n, h')` covers triples inside the
last `n` values.
-/

namespace Ternlog.Min

/-! ## Fast checks -/

@[inline] def okAtom (h m : Tbl) : Bool := h &&& m == 0 || h &&& m == m

/-- `funof3` with the atoms unrolled. -/
def funof3F (h a b c : Tbl) : Bool :=
  let na := ~~~a; let nb := ~~~b; let nc := ~~~c
  okAtom h (na &&& nb &&& nc) && (okAtom h (na &&& nb &&& c) && (okAtom h (na &&& b &&& nc) &&
  (okAtom h (na &&& b &&& c) && (okAtom h (a &&& nb &&& nc) && (okAtom h (a &&& nb &&& c) &&
  (okAtom h (a &&& b &&& nc) && (okAtom h (a &&& b &&& c) && true)))))))

/-- Some missing target is a function of three values of `W` (no allocation). -/
def anyPair (y a : Tbl) : List Tbl → Bool
  | [] => false
  | b :: rest => rest.any (fun c => funof3F y a b c) || anyPair y a rest

def addableF (y : Tbl) : List Tbl → Bool
  | [] => false
  | a :: rest => anyPair y a rest || addableF y rest

/-- `tern` from precomputed atoms. -/
@[inline] def sel (imm : Fin 256) (m0 m1 m2 m3 m4 m5 m6 m7 : Tbl) : Tbl :=
  (if imm.val.testBit 0 then m0 else 0) ||| ((if imm.val.testBit 1 then m1 else 0) |||
  ((if imm.val.testBit 2 then m2 else 0) ||| ((if imm.val.testBit 3 then m3 else 0) |||
  ((if imm.val.testBit 4 then m4 else 0) ||| ((if imm.val.testBit 5 then m5 else 0) |||
  ((if imm.val.testBit 6 then m6 else 0) ||| ((if imm.val.testBit 7 then m7 else 0) ||| 0)))))))

/-- Canonical (top bit clear) and allowed by every order constraint. A triple
whose newest value starts a suffix of length `m` lies inside the suffix of length `n` iff `m ≤ n`. -/
@[inline] def keep (L : List (Nat × Tbl)) (m : Nat) (h : Tbl) : Bool :=
  h.toNat < 32768 && L.all fun e => !(decide (m ≤ e.1)) || decide (h.toNat < e.2.toNat)

def candsTriple (L : List (Nat × Tbl)) (m : Nat) (a b c : Tbl) : List Tbl :=
  let na := ~~~a; let nb := ~~~b; let nc := ~~~c
  let m0 := na &&& nb &&& nc; let m1 := na &&& nb &&& c; let m2 := na &&& b &&& nc
  let m3 := na &&& b &&& c; let m4 := a &&& nb &&& nc; let m5 := a &&& nb &&& c
  let m6 := a &&& b &&& nc; let m7 := a &&& b &&& c
  (List.finRange 256).filterMap fun imm =>
    let h := sel imm m0 m1 m2 m3 m4 m5 m6 m7
    if keep L m h then some h else none

def candsPairs (L : List (Nat × Tbl)) (m : Nat) (a : Tbl) : List Tbl → List Tbl
  | [] => []
  | b :: rest => rest.flatMap (fun c => candsTriple L m a b c) ++ candsPairs L m a rest

def candsF (L : List (Nat × Tbl)) : List Tbl → List Tbl
  | [] => []
  | a :: rest => candsPairs L (rest.length + 1) a rest ++ candsF L rest

/-- Keep the first occurrence of each value (the result is reversed). -/
def dedupAux : List Tbl → Std.HashSet Tbl → List Tbl → List Tbl
  | [], _, acc => acc
  | h :: t, s, acc => if s.contains h then dedupAux t s acc else dedupAux t (s.insert h) (h :: acc)

def dedup (l : List Tbl) : List Tbl := dedupAux l ∅ []

/-! ## The search -/

/-- Can the targets `Y` be reached from `W` (newest first) with at most `G` more
gates, under the order constraints `L`? -/
def psearch (Y : List Tbl) : Nat → List Tbl → List (Nat × Tbl) → Bool
  | G, W, L =>
    let M := missing Y W
    if M.isEmpty then true else
    match G with
    | 0 => false
    | G + 1 =>
      if G + 1 < M.length then false else
      match M.find? (fun y => addableF y W) with
      | some y => psearch Y G (y :: W) L
      | none =>
        if G + 1 == M.length then false
        else (dedup (candsF L W)).any fun h =>
          !W.contains h && !W.contains (~~~h) && psearch Y G (h :: W) ((W.length, h) :: L)

/-- The inputs, newest first. -/
def W0r : List Tbl := [0xff00, 0xf0f0, 0xcccc, 0xaaaa]

/-! ## Fast checks agree with the specification -/

theorem funof3F_eq (h a b c : Tbl) : funof3F h a b c = funof3 h a b c := rfl

theorem anyPair_eq (y a : Tbl) : ∀ rest : List Tbl,
    anyPair y a rest = ((pairs rest).map (fun p => (a, p.1, p.2))).any
      (fun t => funof3 y t.1 t.2.1 t.2.2)
  | [] => rfl
  | b :: rest => by
    simp only [anyPair, pairs, List.map_append, List.map_map, List.any_append, anyPair_eq y a rest]
    simp [List.any_map, Function.comp_def, funof3F_eq]

theorem addableF_eq (y : Tbl) : ∀ W : List Tbl, addableF y W = addable W y
  | [] => rfl
  | a :: rest => by
    simp only [addableF, addable, triples, List.any_append, anyPair_eq, addableF_eq y rest]

theorem addableF_complete (W : List Tbl) (y : Tbl) (hW : 3 ≤ W.length) (ha : Avail W y) :
    addableF y W = true := by
  rw [addableF_eq]; exact addable_complete W y hW ha

theorem sel_eq (imm : Fin 256) (a b c : Tbl) :
    sel imm (~~~a &&& ~~~b &&& ~~~c) (~~~a &&& ~~~b &&& c) (~~~a &&& b &&& ~~~c) (~~~a &&& b &&& c)
      (a &&& ~~~b &&& ~~~c) (a &&& ~~~b &&& c) (a &&& b &&& ~~~c) (a &&& b &&& c) = tern imm a b c := rfl

/-! ## Candidates -/

theorem mem_triples_split {α : Type} : ∀ (W : List α) (t : α × α × α), t ∈ triples W →
    ∃ pre rest, W = pre ++ t.1 :: rest ∧ (t.2.1, t.2.2) ∈ pairs rest
  | [], _, h => by simp [triples] at h
  | w :: r, t, h => by
    simp only [triples, List.mem_append, List.mem_map] at h
    rcases h with ⟨p, hp, rfl⟩ | h
    · exact ⟨[], r, rfl, by simpa using hp⟩
    · obtain ⟨pre, rest, hW, hp⟩ := mem_triples_split r t h
      exact ⟨w :: pre, rest, by simp [hW], hp⟩

theorem mem_pairs {α : Type} : ∀ (l : List α) (b c : α), (b, c) ∈ pairs l → b ∈ l ∧ c ∈ l
  | [], _, _, h => by simp [pairs] at h
  | a :: l, b, c, h => by
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨c', hc', h1, h2⟩ | h
    · rw [← h1, ← h2]; exact ⟨by simp, List.mem_cons_of_mem _ hc'⟩
    · obtain ⟨hb, hc⟩ := mem_pairs l b c h
      exact ⟨List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hc⟩

theorem mem_candsPairs (L : List (Nat × Tbl)) (m : Nat) (a h : Tbl) :
    ∀ (rest : List Tbl) (b c : Tbl), (b, c) ∈ pairs rest → h ∈ candsTriple L m a b c →
      h ∈ candsPairs L m a rest
  | [], _, _, hp, _ => by simp [pairs] at hp
  | b' :: rest, b, c, hp, hh => by
    simp only [pairs, List.mem_append, List.mem_map] at hp
    simp only [candsPairs, List.mem_append, List.mem_flatMap]
    rcases hp with ⟨c', hc', heq⟩ | hp
    · simp only [Prod.mk.injEq] at heq
      rw [← heq.1, ← heq.2] at hh
      exact Or.inl ⟨c', hc', hh⟩
    · exact Or.inr (mem_candsPairs L m a h rest b c hp hh)

theorem mem_candsF (L : List (Nat × Tbl)) (h a b c : Tbl) :
    ∀ (pre rest : List Tbl), (b, c) ∈ pairs rest → h ∈ candsTriple L (rest.length + 1) a b c →
      h ∈ candsF L (pre ++ a :: rest)
  | [], rest, hp, hh => by
    simp only [List.nil_append, candsF, List.mem_append]
    exact Or.inl (mem_candsPairs L _ a h rest b c hp hh)
  | w :: pre, rest, hp, hh => by
    simp only [List.cons_append, candsF, List.mem_append]
    exact Or.inr (mem_candsF L h a b c pre rest hp hh)

theorem mem_candsTriple (L : List (Nat × Tbl)) (m : Nat) (a b c : Tbl) (imm : Fin 256)
    (hk : keep L m (tern imm a b c) = true) : tern imm a b c ∈ candsTriple L m a b c := by
  simp only [candsTriple, List.mem_filterMap]
  refine ⟨imm, List.mem_finRange imm, ?_⟩
  rw [sel_eq, hk]; rfl

theorem mem_dedupAux : ∀ (l : List Tbl) (s : Std.HashSet Tbl) (acc : List Tbl),
    (∀ v, s.contains v = true → v ∈ acc) → ∀ v, (v ∈ l ∨ v ∈ acc) → v ∈ dedupAux l s acc
  | [], _, _, _, v, hv => by simpa [dedupAux] using hv
  | h :: t, s, acc, hinv, v, hv => by
    simp only [dedupAux]
    split
    · rename_i hc
      apply mem_dedupAux t s acc hinv v
      simp only [List.mem_cons] at hv
      rcases hv with (rfl | hv) | hv
      · exact Or.inr (hinv v hc)
      · exact Or.inl hv
      · exact Or.inr hv
    · apply mem_dedupAux t (s.insert h) (h :: acc)
      · intro u hu
        rw [Std.HashSet.contains_insert] at hu
        simp only [Bool.or_eq_true, beq_iff_eq] at hu
        rcases hu with rfl | hu
        · simp
        · exact List.mem_cons_of_mem _ (hinv u hu)
      · simp only [List.mem_cons] at hv ⊢
        rcases hv with (rfl | hv) | hv
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hv
        · exact Or.inr (Or.inr hv)

theorem mem_dedup (l : List Tbl) (v : Tbl) (hv : v ∈ l) : v ∈ dedup l :=
  mem_dedupAux l ∅ [] (by simp) v (Or.inl hv)

/-! ## Complements -/

theorem getLsbD_not16 (v : Tbl) (i : Nat) (hi : i < 16) : (~~~v).getLsbD i = !v.getLsbD i := by
  simp [hi]

theorem not_not16 (v : Tbl) : ~~~(~~~v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

/-- `v'` carries the same information as `v`. -/
def Agree (v v' : Tbl) : Prop := v' = v ∨ v' = ~~~v

theorem Agree.eq_iff {v v' : Tbl} (h : Agree v v') (x y : Fin 16) :
    v'.getLsbD x = v'.getLsbD y ↔ v.getLsbD x = v.getLsbD y := by
  rcases h with rfl | rfl
  · rfl
  · rw [getLsbD_not16 _ _ x.isLt, getLsbD_not16 _ _ y.isLt]; cases v.getLsbD x <;> cases v.getLsbD y <;> simp

theorem FunOfL.agree {h a b c a' b' c' : Tbl} (hf : FunOfL h [a, b, c])
    (ha : Agree a a') (hb : Agree b b') (hc : Agree c c') : FunOfL h [a', b', c'] := by
  intro x y hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hxy
  apply hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨(ha.eq_iff x y).1 hxy.1, (hb.eq_iff x y).1 hxy.2.1, (hc.eq_iff x y).1 hxy.2.2⟩

theorem FunOfL.compl {h : Tbl} {L : List Tbl} (hf : FunOfL h L) : FunOfL (~~~h) L := by
  intro x y hxy
  rw [getLsbD_not16 _ _ x.isLt, getLsbD_not16 _ _ y.isLt, hf x y hxy]

/-- Every value of `W` or its complement is in `W'`. -/
def CSub (W W' : List Tbl) : Prop := ∀ v ∈ W, v ∈ W' ∨ ~~~v ∈ W'

theorem Avail.cmono {W W' : List Tbl} {h : Tbl} (hs : CSub W W') : Avail W h → Avail W' h := by
  rintro ⟨a, b, c, ha, hb, hc, hf⟩
  have pick : ∀ z : Tbl, (z ∈ W ∨ z = 0) → ∃ z', (z' ∈ W' ∨ z' = 0) ∧ Agree z z' := by
    intro z hz
    rcases hz with hz | rfl
    · rcases hs z hz with h' | h'
      · exact ⟨z, Or.inl h', Or.inl rfl⟩
      · exact ⟨~~~z, Or.inl h', Or.inr rfl⟩
    · exact ⟨0, Or.inr rfl, Or.inl rfl⟩
  obtain ⟨a', ha', haa⟩ := pick a ha
  obtain ⟨b', hb', hbb⟩ := pick b hb
  obtain ⟨c', hc', hcc⟩ := pick c hc
  exact ⟨a', b', c', ha', hb', hc', hf.agree haa hbb hcc⟩

theorem Avail.compl {W : List Tbl} {h : Tbl} : Avail W h → Avail W (~~~h) := by
  rintro ⟨a, b, c, ha, hb, hc, hf⟩
  exact ⟨a, b, c, ha, hb, hc, hf.compl⟩

theorem Avail.of_compl_mem {W : List Tbl} {h : Tbl} (hm : ~~~h ∈ W) : Avail W h := by
  refine ⟨~~~h, ~~~h, ~~~h, Or.inl hm, Or.inl hm, Or.inl hm, ?_⟩
  have : FunOfL (~~~h) [~~~h, ~~~h, ~~~h] := fun x y hxy => hxy _ (by simp)
  simpa [not_not16] using this.compl

theorem CSub.snoc {W W' : List Tbl} (v : Tbl) (hs : CSub W W') : CSub (W ++ [v]) (W' ++ [v]) := by
  intro u hu
  simp only [List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · rcases hs u hu with h | h <;> simp [h]
  · simp

theorem Valid.cmono : ∀ (vs W W' : List Tbl), CSub W W' → Valid W vs → Valid W' vs
  | [], _, _, _, _ => trivial
  | v :: vs, _, _, hs, ⟨ha, hv⟩ => ⟨ha.cmono hs, Valid.cmono vs _ _ (hs.snoc v) hv⟩

/-- Dropping values that are already present (up to complement) keeps a sequence valid. -/
theorem Valid.filter_new (K : List Tbl) : ∀ (vs W : List Tbl), (∀ k ∈ K, k ∈ W) → Valid W vs →
    Valid W (vs.filter fun v => !(K.contains v || K.contains (~~~v)))
  | [], _, _, _ => trivial
  | v :: vs, W, hK, ⟨ha, hv⟩ => by
    simp only [List.filter_cons]
    split
    · refine ⟨ha, Valid.filter_new K vs (W ++ [v]) (fun k hk => by simp [hK k hk]) hv⟩
    · rename_i hc
      have hc : v ∈ K ∨ ~~~v ∈ K := by
        apply Classical.byContradiction; intro hn
        simp only [not_or] at hn
        apply hc; simp [hn.1, hn.2]
      apply Valid.filter_new K vs W hK
      apply Valid.cmono vs (W ++ [v]) W _ hv
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact Or.inl hu
      · rcases hc with hc | hc
        · exact Or.inl (hK u hc)
        · exact Or.inr (hK _ hc)

/-! ## Canonical values and the maximal choice -/

/-- The representative of `{v, ~v}` with the top bit clear. -/
def canon (v : Tbl) : Tbl := if v.toNat < 32768 then v else ~~~v

theorem toNat_not16 (v : Tbl) : (~~~v).toNat = 65535 - v.toNat := by
  rw [BitVec.toNat_not]

theorem canon_lt (v : Tbl) : (canon v).toNat < 32768 := by
  unfold canon; split
  · assumption
  · rw [toNat_not16]; have := v.isLt; simp at this; omega

theorem canon_agree (v : Tbl) : Agree v (canon v) := by
  unfold canon; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem canon_compl (v : Tbl) : canon (~~~v) = canon v := by
  unfold canon
  rw [toNat_not16, not_not16]
  have := v.isLt; simp at this
  split <;> split <;> first | rfl | (exfalso; omega)

theorem exists_max {α : Type} (f : α → Nat) (P : α → Prop) :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → f y ≤ f x
  | [], ⟨_, hx, _⟩ => by simp at hx
  | a :: l, hex => by
    classical
    by_cases hl : ∃ x ∈ l, P x
    · obtain ⟨m, hm, hPm, hmax⟩ := exists_max f P l hl
      by_cases ha : P a ∧ f m ≤ f a
      · refine ⟨a, by simp, ha.1, ?_⟩
        intro y hy hPy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax y hy hPy) ha.2
      · refine ⟨m, List.mem_cons_of_mem _ hm, hPm, ?_⟩
        intro y hy hPy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Nat.le_of_lt (Nat.lt_of_not_le fun h => ha ⟨hPy, h⟩)
        · exact hmax y hy hPy
    · obtain ⟨x, hx, hPx⟩ := hex
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨x, by simp, hPx, ?_⟩
        intro y hy hPy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Nat.le_refl _
        · exact absurd ⟨y, hy, hPy⟩ hl
      · exact absurd ⟨x, hx, hPx⟩ hl

/-! ## Completeness -/

/-- The order constraints: each `(n, h')` was chosen when `W` had `n` values (its
last `n` values now), `h'` is in `W`, and every value of `vs` computable from
those `n` values is at most `h'` after canonicalisation. -/
def OrderInv (L : List (Nat × Tbl)) (W vs : List Tbl) : Prop :=
  ∀ e ∈ L, e.1 ≤ W.length ∧ e.2 ∈ W ∧
    ∀ v ∈ vs, Avail (W.drop (W.length - e.1)) v → (canon v).toNat ≤ e.2.toNat

theorem OrderInv.cons {L : List (Nat × Tbl)} {W vs vs' : List Tbl} (x : Tbl) (hI : OrderInv L W vs)
    (hs : ∀ v ∈ vs', v ∈ vs) : OrderInv L (x :: W) vs' := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := hI e he
  refine ⟨by simp; omega, List.mem_cons_of_mem _ h2, ?_⟩
  intro v hv ha
  have hd : (x :: W).drop ((x :: W).length - e.1) = W.drop (W.length - e.1) := by
    simp only [List.length_cons]
    rw [show W.length + 1 - e.1 = (W.length - e.1) + 1 by omega, List.drop_succ_cons]
  rw [hd] at ha
  exact h3 v (hs v hv) ha

theorem drop_suffix {α : Type} (pre rest : List α) (n : Nat)
    (hn : rest.length ≤ n) (hle : n ≤ (pre ++ rest).length) :
    ∀ v ∈ rest, v ∈ (pre ++ rest).drop ((pre ++ rest).length - n) := by
  intro v hv
  have : rest = ((pre ++ rest).drop ((pre ++ rest).length - n)).drop (n - rest.length) := by
    rw [List.drop_drop]
    simp only [List.length_append] at hle ⊢
    rw [show pre.length + rest.length - n + (n - rest.length) = pre.length by omega, List.drop_left]
  rw [this] at hv
  exact List.mem_of_mem_drop hv

/-- **Completeness of the pruned search.** -/
theorem psearch_complete (Y : List Tbl) (hY : Y.Nodup) :
    ∀ (G : Nat) (W L : List _) (vs : List Tbl), 3 ≤ W.length → vs.length ≤ G → Valid W vs →
      (∀ y ∈ Y, y ∈ W ∨ y ∈ vs) → OrderInv L W vs → psearch Y G W L = true := by
  intro G
  induction G with
  | zero =>
    intro W L vs _ hlen _ hcov _
    have : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold psearch
    have : (missing Y W).isEmpty = true := by
      simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_missing]
      intro y ⟨hy, hn⟩; simpa [hn] using hcov y hy
    simp [this]
  | succ G ih =>
    intro W L vs hW hlen hv hcov hI
    unfold psearch
    simp only
    split
    · rfl
    rename_i hne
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
      apply ih (y :: W) L (pre ++ post) (by simp; omega) (by simp at hlen ⊢; omega)
        (Valid.mono _ _ _ (fun u hu => by simp at hu ⊢; rcases hu with h | h <;> simp [h]) (Valid.remove pre W y post hv))
      · intro y' hy'
        rcases hcov y' hy' with h | h
        · left; simp [h]
        · simp only [List.mem_append, List.mem_cons] at h
          rcases h with h | rfl | h
          · right; simp [h]
          · left; simp
          · right; simp [h]
      · exact hI.cons y (fun u hu => by simp at hu ⊢; rcases hu with h | h <;> simp [h])
    · rename_i hfind
      rw [List.find?_eq_none] at hfind
      have hnadd : ∀ y ∈ missing Y W, ¬ Avail W y := fun y hy ha =>
        hfind y hy (addableF_complete W y hW ha)
      -- drop the values already present up to complement
      obtain ⟨vs', hvs'⟩ : ∃ l, l = vs.filter fun v => !(W.contains v || W.contains (~~~v)) := ⟨_, rfl⟩
      have hvs'sub : ∀ v ∈ vs', v ∈ vs := fun v hv => (List.mem_filter.mp (hvs' ▸ hv)).1
      have hvs'new : ∀ v ∈ vs', v ∉ W ∧ ~~~v ∉ W := by
        intro v hv
        have := (List.mem_filter.mp (hvs' ▸ hv)).2
        simpa using this
      have hv' : Valid W vs' := hvs' ▸ Valid.filter_new W vs W (fun k hk => hk) hv
      have hM' : ∀ y ∈ missing Y W, y ∈ vs' := by
        intro y hy
        rw [hvs']
        refine List.mem_filter.mpr ⟨hMsub y hy, ?_⟩
        have hyW := (mem_missing.mp hy).2
        have hcW : ~~~y ∉ W := fun hm => hnadd y hy (Avail.of_compl_mem hm)
        simp [hyW, hcW]
      -- the computable value of vs' with the largest canonical form
      obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hne)
      have hex : ∃ x ∈ vs', Avail W x := by
        obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hM' y0 hy0))
        subst hxs
        exact ⟨x, by simp, hv'.1⟩
      obtain ⟨v, hvmem, hvA, hvmax⟩ := exists_max (fun x => (canon x).toNat) (Avail W) vs' hex
      have hvM : v ∉ missing Y W := fun hm => hnadd v hm hvA
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hvmem
      have hrest : ∀ u ∈ pre ++ post, u ∈ vs' := by
        intro u hu; rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hMrest : ∀ y ∈ missing Y W, y ∈ pre ++ post := by
        intro y hy
        have := hM' y hy
        rw [hsplit] at this
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h | rfl | h
        · exact Or.inl h
        · exact absurd hy hvM
        · exact Or.inr h
      have hlen' : (pre ++ post).length + 1 ≤ vs.length := by
        have h1 : vs'.length ≤ vs.length := hvs' ▸ List.length_filter_le _ _
        have h2 : vs'.length = (pre ++ post).length + 1 := by rw [hsplit]; simp; omega
        omega
      have hMlen' : (missing Y W).length ≤ (pre ++ post).length :=
        List.Nodup.length_le_of_subset hMnodup hMrest
      rw [ite_eq_right (by simp; omega)]
      -- the value tried: canonical form of v
      have hcv := canon_agree v
      have hcA : Avail W (canon v) := by
        rcases hcv with h | h
        · rw [h]; exact hvA
        · rw [h]; exact hvA.compl
      have hnew := hvs'new v hvmem
      have hcW : canon v ∉ W := by
        rcases hcv with h | h
        · rw [h]; exact hnew.1
        · rw [h]; exact hnew.2
      have hccW : ~~~canon v ∉ W := by
        rcases hcv with h | h
        · rw [h]; exact hnew.2
        · rw [h, not_not16]; exact hnew.1
      -- a valid sequence starting with canon v
      have hvalid : Valid (canon v :: W) (pre ++ post) := by
        rw [hsplit] at hv'
        have hrem := Valid.remove pre W v post hv'
        apply Valid.cmono _ (W ++ [v])
        · intro u hu
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hu)
          · rcases hcv with h | h
            · left; rw [h]; simp
            · right; rw [h]; simp
        · exact hrem
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨canon v, ?_, ⟨?_, ?_⟩, ?_⟩
      · -- canon v is a candidate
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
          -- the triple lies in the last e.1 values, so v was computable there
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
          have hle := he3 v (hvs'sub v hvmem) hAv
          have hne : canon v ≠ e.2 := fun h => hcW (h ▸ he2)
          have hne' : (canon v).toNat ≠ e.2.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        · left; exact hm
      · simpa using hcW
      · simpa using hccW
      · apply ih (canon v :: W) ((W.length, canon v) :: L) (pre ++ post) (by simp; omega) (by omega)
          hvalid
        · intro y hy
          rcases hcov y hy with h | h
          · left; simp [h]
          · by_cases hyW : y ∈ W
            · left; simp [hyW]
            · right; exact hMrest y (mem_missing.mpr ⟨hy, hyW⟩)
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · refine ⟨by simp, by simp, ?_⟩
            intro u hu hA
            have : (canon v :: W).drop ((canon v :: W).length - W.length) = W := by simp
            rw [this] at hA
            exact hvmax u (hrest u hu) hA
          · exact hI.cons (canon v) (fun u hu => hvs'sub u (hrest u hu)) e he

/-- **Gate-count lower bound from the pruned search.** -/
theorem min_gates_p (S : Sbox) (G : Nat) (hS : TargetsOK S) (hs : psearch (colTables S) G W0r [] = false)
    (p : Prog) (h : Computes p S) : G < p.gates.length := by
  obtain ⟨vs, hlen, hv, hcov⟩ := program_values S hS p h
  have hperm : ∀ v ∈ W0, v ∈ W0r := by
    intro v hv
    simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [W0r]
  apply Nat.lt_of_not_le
  intro hle
  have := psearch_complete (colTables S) hS.2.1 G W0r [] vs (by simp [W0r]) (by omega)
    (Valid.mono _ _ _ hperm hv) (fun y hy => (hcov y hy).imp_left (hperm y)) (by simp [OrderInv])
  rw [hs] at this; exact Bool.false_ne_true this

end Ternlog.Min
