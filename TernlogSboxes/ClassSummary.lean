import TernlogSboxes.Classes

/-!
# Summary claims of section 4 over the rows of appendix C

Proven here: the rows are well formed (302 rows, distinct labels, distinct
canonical forms), every listed program has at most 7 gates, exactly the rows
`1-8_5` and `1-8_6` use 7, and the table of section 4 (classes by two-input
cost and ternlog cost) matches the rows.

Not proven here: that the 302 canonical forms are canonical (lexicographically
smallest in their class), that they cover all classes, and that no class has a
cheaper member (the "every minimum is proven" claim, which rests on the SAT
and exhaustive searches).
-/

namespace Ternlog.Classes

theorem rows_length : rows.length = 302 := by decide +kernel

theorem labels_nodup : (rows.map Row.label).Nodup := by decide +kernel

theorem canons_nodup : (rows.map Row.canon).Nodup := by decide +kernel

theorem gateCounts_eq : rows.map (fun r => r.prog.gates.length) = gateCounts := by decide +kernel

/-- Every listed cheapest member needs at most 7 gates. -/
theorem all_le_seven : ∀ r ∈ rows, r.prog.gates.length ≤ 7 := by decide +kernel

/-- Only classes 1-8_5 and 1-8_6 use 7 gates. -/
theorem seven_gate_rows :
    (rows.filter (fun r => r.prog.gates.length == 7)).map Row.label = ["1-8_5", "1-8_6"] := by
  decide +kernel

/-- Number of rows with the given two-input cost and ternlog gate count. -/
def count (c2 : String) (g : Nat) : Nat :=
  (rows.filter (fun r => r.twoInputCost == c2 && r.prog.gates.length == g)).length

/-- The table of section 4: two-input cost (Ullrich et al.) against ternlog cost. -/
def section4Table : List (String × List Nat) :=
  -- two-input cost, classes with 0, 1, ..., 7 ternlog gates
  [("0",   [1, 0, 0, 0, 0, 0, 0, 0]),
   ("3",   [0, 1, 0, 0, 0, 0, 0, 0]),
   ("4",   [0, 0, 1, 0, 0, 0, 0, 0]),
   ("5",   [0, 0, 3, 0, 0, 0, 0, 0]),
   ("6",   [0, 0, 1, 1, 0, 0, 0, 0]),
   ("7",   [0, 0, 0, 10, 0, 0, 0, 0]),
   ("8",   [0, 0, 0, 4, 6, 0, 0, 0]),
   ("9",   [0, 0, 0, 0, 20, 0, 0, 0]),
   ("10",  [0, 0, 0, 0, 15, 13, 0, 0]),
   ("11",  [0, 0, 0, 0, 1, 66, 0, 0]),
   ("12",  [0, 0, 0, 0, 0, 53, 27, 0]),
   ("13",  [0, 0, 0, 0, 0, 8, 41, 0]),
   ("13+", [0, 0, 0, 0, 0, 5, 23, 2])]

theorem section4_table :
    section4Table.all (fun (c2, ns) => (List.range 8).map (count c2) == ns) = true ∧
    (section4Table.map (fun (_, ns) => ns.sum)).sum = 302 := by
  decide +kernel

end Ternlog.Classes
