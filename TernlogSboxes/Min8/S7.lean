import TernlogSboxes.MinSearch
import TernlogSboxes.MinSerpent

/-! `psearch ... 7 W0r [] = false` by `native_decide` (compiled code, trusted via
`Lean.ofReduceBool`); everything else is checked by the kernel. -/

namespace Ternlog.Serpent
open Ternlog.Min

theorem S7_search7 : psearch (colTables S7) 7 W0r [] = false := by native_decide

/-- S7 needs exactly 8 gates: the A.1 program has 8, and 7 are impossible. -/
theorem S7_min_eight : MinGates S7 8 :=
  ⟨⟨A1.S7, A1.S7_correct, by decide⟩, min_gates_p S7 7 S7_targets S7_search7⟩

end Ternlog.Serpent
