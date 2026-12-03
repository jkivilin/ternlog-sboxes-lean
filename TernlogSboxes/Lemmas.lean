import TernlogSboxes.Basic

/-! # General lemmas about `evalNodes` -/

namespace Ternlog

theorem getD_snoc {α : Type} (l : List α) (v d : α) (n : Nat) :
    (l ++ [v]).getD n d = if n < l.length then l.getD n d else if n = l.length then v else d := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]
    split
    · subst_vars; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem getD_take {α : Type} (l : List α) (k n : Nat) (d : α) :
    (l.take k).getD n d = if n < k then l.getD n d else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> simp

theorem getD_of_length_le {α : Type} (l : List α) (n : Nat) (d : α) (h : l.length ≤ n) :
    l.getD n d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

section
variable {α : Type} (op : Fin 256 → α → α → α → α) (dflt : α)

theorem length_evalNodes (gs : List Gate) (acc : List α) :
    (evalNodes op dflt gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [evalNodes, ih]; omega

theorem take_evalNodes (gs : List Gate) (acc : List α) :
    (evalNodes op dflt gs acc).take acc.length = acc := by
  induction gs generalizing acc with
  | nil => simp [evalNodes]
  | cons g gs ih =>
    simp only [evalNodes]
    have := ih (acc ++ [op g.imm (acc.getD g.a dflt) (acc.getD g.b dflt) (acc.getD g.c dflt)])
    rw [List.length_append, List.length_singleton] at this
    rw [show acc.length = min acc.length (acc.length + 1) by omega, ← List.take_take, this]
    simp

/-- Evaluation keeps the values already computed. -/
theorem getD_evalNodes_lt (gs : List Gate) (acc : List α) (n : Nat) (h : n < acc.length) :
    (evalNodes op dflt gs acc).getD n dflt = acc.getD n dflt := by
  conv => rhs; rw [← take_evalNodes op dflt gs acc]
  rw [getD_take, ite_eq_left h]

/-- The value of the node of gate `i`: the gate applied to the operand values
available when it is evaluated (the nodes before it; later nodes read `dflt`). -/
theorem getD_evalNodes_gate (gs : List Gate) (acc : List α) (i : Nat) (hi : i < gs.length) :
    (evalNodes op dflt gs acc).getD (acc.length + i) dflt =
      let pre := (evalNodes op dflt gs acc).take (acc.length + i)
      op gs[i].imm (pre.getD gs[i].a dflt) (pre.getD gs[i].b dflt) (pre.getD gs[i].c dflt) := by
  induction gs generalizing acc i with
  | nil => simp at hi
  | cons g gs ih =>
    simp only [evalNodes]
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hpre := take_evalNodes op dflt gs
        (acc ++ [op g.imm (acc.getD g.a dflt) (acc.getD g.b dflt) (acc.getD g.c dflt)])
      rw [getD_evalNodes_lt op dflt gs _ _ (by simp)]
      have : (evalNodes op dflt gs
          (acc ++ [op g.imm (acc.getD g.a dflt) (acc.getD g.b dflt) (acc.getD g.c dflt)])).take acc.length = acc := by
        rw [List.length_append, List.length_singleton] at hpre
        rw [show acc.length = min acc.length (acc.length + 1) by omega, ← List.take_take, hpre]
        simp
      rw [this, getD_snoc, ite_eq_right (by omega), ite_eq_left rfl]
    | succ i =>
      have := ih (acc ++ [op g.imm (acc.getD g.a dflt) (acc.getD g.b dflt) (acc.getD g.c dflt)]) i
        (by simpa using hi)
      simp only [List.length_append, List.length_singleton] at this
      simp only [List.getElem_cons_succ]
      rw [show acc.length + (i + 1) = acc.length + 1 + i by omega]
      exact this

end

/-- Node `4 + i` of a program is gate `i` applied to the values before it. -/
theorem nodes_gate (p : Prog) (x i : Nat) (hi : i < p.gates.length) :
    (nodes p x).getD (4 + i) false =
      let pre := (nodes p x).take (4 + i)
      gate p.gates[i].imm (pre.getD p.gates[i].a false) (pre.getD p.gates[i].b false)
        (pre.getD p.gates[i].c false) :=
  getD_evalNodes_gate gate false p.gates (inputs x) i hi

theorem nodes_input (p : Prog) (x n : Nat) (h : n < 4) :
    (nodes p x).getD n false = (inputs x).getD n false :=
  getD_evalNodes_lt gate false p.gates (inputs x) n h

theorem length_nodes (p : Prog) (x : Nat) : (nodes p x).length = 4 + p.gates.length := by
  simp [nodes, length_evalNodes, inputs]

end Ternlog
