import TernlogSboxes.MinGates
import TernlogSboxes.Serpent

/-!
# No Serpent inverse S-box has a program with 6 gates or fewer

`search ... 6 W0 = false` is evaluated by `native_decide` (compiled code, trusted
via `Lean.ofReduceBool`); everything else is checked by the kernel.
-/

namespace Ternlog.Serpent
open Ternlog.Min

theorem S0i_targets : TargetsOK S0i := by decide +kernel
theorem S0i_search6 : search (colTables S0i) 6 W0 = false := by native_decide
/-- Every program computing S0i has at least 7 gates. -/
theorem S0i_ge_seven (p : Prog) (h : Computes p S0i) : 7 ≤ p.gates.length :=
  min_gates S0i 6 S0i_targets S0i_search6 p h

theorem S1i_targets : TargetsOK S1i := by decide +kernel
theorem S1i_search6 : search (colTables S1i) 6 W0 = false := by native_decide
/-- Every program computing S1i has at least 7 gates. -/
theorem S1i_ge_seven (p : Prog) (h : Computes p S1i) : 7 ≤ p.gates.length :=
  min_gates S1i 6 S1i_targets S1i_search6 p h

theorem S2i_targets : TargetsOK S2i := by decide +kernel
theorem S2i_search6 : search (colTables S2i) 6 W0 = false := by native_decide
/-- Every program computing S2i has at least 7 gates. -/
theorem S2i_ge_seven (p : Prog) (h : Computes p S2i) : 7 ≤ p.gates.length :=
  min_gates S2i 6 S2i_targets S2i_search6 p h

theorem S3i_targets : TargetsOK S3i := by decide +kernel
theorem S3i_search6 : search (colTables S3i) 6 W0 = false := by native_decide
/-- Every program computing S3i has at least 7 gates. -/
theorem S3i_ge_seven (p : Prog) (h : Computes p S3i) : 7 ≤ p.gates.length :=
  min_gates S3i 6 S3i_targets S3i_search6 p h

theorem S4i_targets : TargetsOK S4i := by decide +kernel
theorem S4i_search6 : search (colTables S4i) 6 W0 = false := by native_decide
/-- Every program computing S4i has at least 7 gates. -/
theorem S4i_ge_seven (p : Prog) (h : Computes p S4i) : 7 ≤ p.gates.length :=
  min_gates S4i 6 S4i_targets S4i_search6 p h

theorem S5i_targets : TargetsOK S5i := by decide +kernel
theorem S5i_search6 : search (colTables S5i) 6 W0 = false := by native_decide
/-- Every program computing S5i has at least 7 gates. -/
theorem S5i_ge_seven (p : Prog) (h : Computes p S5i) : 7 ≤ p.gates.length :=
  min_gates S5i 6 S5i_targets S5i_search6 p h

theorem S6i_targets : TargetsOK S6i := by decide +kernel
theorem S6i_search6 : search (colTables S6i) 6 W0 = false := by native_decide
/-- Every program computing S6i has at least 7 gates. -/
theorem S6i_ge_seven (p : Prog) (h : Computes p S6i) : 7 ≤ p.gates.length :=
  min_gates S6i 6 S6i_targets S6i_search6 p h

theorem S7i_targets : TargetsOK S7i := by decide +kernel
theorem S7i_search6 : search (colTables S7i) 6 W0 = false := by native_decide
/-- Every program computing S7i has at least 7 gates. -/
theorem S7i_ge_seven (p : Prog) (h : Computes p S7i) : 7 ≤ p.gates.length :=
  min_gates S7i 6 S7i_targets S7i_search6 p h

end Ternlog.Serpent
