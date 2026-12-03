import TernlogSboxes.MinGates
import TernlogSboxes.Serpent

/-!
# No Serpent encryption S-box has a program with 6 gates or fewer

`search ... 6 W0 = false` is evaluated by `native_decide` (compiled code, trusted
via `Lean.ofReduceBool`); everything else is checked by the kernel.
-/

namespace Ternlog.Serpent
open Ternlog.Min

theorem S0_targets : TargetsOK S0 := by decide +kernel
theorem S0_search6 : search (colTables S0) 6 W0 = false := by native_decide
/-- Every program computing S0 has at least 7 gates. -/
theorem S0_ge_seven (p : Prog) (h : Computes p S0) : 7 ≤ p.gates.length :=
  min_gates S0 6 S0_targets S0_search6 p h

theorem S1_targets : TargetsOK S1 := by decide +kernel
theorem S1_search6 : search (colTables S1) 6 W0 = false := by native_decide
/-- Every program computing S1 has at least 7 gates. -/
theorem S1_ge_seven (p : Prog) (h : Computes p S1) : 7 ≤ p.gates.length :=
  min_gates S1 6 S1_targets S1_search6 p h

theorem S2_targets : TargetsOK S2 := by decide +kernel
theorem S2_search6 : search (colTables S2) 6 W0 = false := by native_decide
/-- Every program computing S2 has at least 7 gates. -/
theorem S2_ge_seven (p : Prog) (h : Computes p S2) : 7 ≤ p.gates.length :=
  min_gates S2 6 S2_targets S2_search6 p h

theorem S3_targets : TargetsOK S3 := by decide +kernel
theorem S3_search6 : search (colTables S3) 6 W0 = false := by native_decide
/-- Every program computing S3 has at least 7 gates. -/
theorem S3_ge_seven (p : Prog) (h : Computes p S3) : 7 ≤ p.gates.length :=
  min_gates S3 6 S3_targets S3_search6 p h

theorem S4_targets : TargetsOK S4 := by decide +kernel
theorem S4_search6 : search (colTables S4) 6 W0 = false := by native_decide
/-- Every program computing S4 has at least 7 gates. -/
theorem S4_ge_seven (p : Prog) (h : Computes p S4) : 7 ≤ p.gates.length :=
  min_gates S4 6 S4_targets S4_search6 p h

theorem S5_targets : TargetsOK S5 := by decide +kernel
theorem S5_search6 : search (colTables S5) 6 W0 = false := by native_decide
/-- Every program computing S5 has at least 7 gates. -/
theorem S5_ge_seven (p : Prog) (h : Computes p S5) : 7 ≤ p.gates.length :=
  min_gates S5 6 S5_targets S5_search6 p h

theorem S6_targets : TargetsOK S6 := by decide +kernel
theorem S6_search6 : search (colTables S6) 6 W0 = false := by native_decide
/-- Every program computing S6 has at least 7 gates. -/
theorem S6_ge_seven (p : Prog) (h : Computes p S6) : 7 ≤ p.gates.length :=
  min_gates S6 6 S6_targets S6_search6 p h

theorem S7_targets : TargetsOK S7 := by decide +kernel
theorem S7_search6 : search (colTables S7) 6 W0 = false := by native_decide
/-- Every program computing S7 has at least 7 gates. -/
theorem S7_ge_seven (p : Prog) (h : Computes p S7) : 7 ≤ p.gates.length :=
  min_gates S7 6 S7_targets S7_search6 p h

end Ternlog.Serpent
