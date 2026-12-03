import TernlogSboxes.MinSearch
import TernlogSboxes.MinSerpent

/-! `psearch ... 7 W0r [] = false` by `native_decide` (compiled code, trusted via
`Lean.ofReduceBool`); everything else is checked by the kernel. -/

namespace Ternlog.Serpent
open Ternlog.Min

theorem S3i_search7 : psearch (colTables S3i) 7 W0r [] = false := by native_decide

/-- S3i needs exactly 8 gates: the A.1 program has 8, and 7 are impossible. -/
theorem S3i_min_eight : MinGates S3i 8 :=
  ⟨⟨A1.S3i, A1.S3i_correct, by decide⟩, min_gates_p S3i 7 S3i_targets S3i_search7⟩

end Ternlog.Serpent
