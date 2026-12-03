import TernlogSboxes.MinSearch
import TernlogSboxes.MinSerpent

/-! `psearch ... 7 W0r [] = false` by `native_decide` (compiled code, trusted via
`Lean.ofReduceBool`); everything else is checked by the kernel. -/

namespace Ternlog.Serpent
open Ternlog.Min

theorem S7i_search7 : psearch (colTables S7i) 7 W0r [] = false := by native_decide

/-- S7i needs exactly 8 gates: the A.1 program has 8, and 7 are impossible. -/
theorem S7i_min_eight : MinGates S7i 8 :=
  ⟨⟨A1.S7i, A1.S7i_correct, by decide⟩, min_gates_p S7i 7 S7i_targets S7i_search7⟩

end Ternlog.Serpent
