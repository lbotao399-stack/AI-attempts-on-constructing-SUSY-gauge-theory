import SpinSkew
import VolumeSign
import VolumeSign02
import VolumeSign03
import VolumeSign12
import VolumeSign13
import VolumeSign23

/-!
# The curl is the Hodge dual of the skew axial derivative
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem dual01 (T : Theory) : T.C3 0 1 = skew T T.C1 2 3 := by
  simp [C3, lc01, skew, C1, Fin.sum_univ_four]
  module

theorem dual02 (T : Theory) : T.C3 0 2 = skew T T.C1 3 1 := by
  simp [C3, lc02, skew, C1, Fin.sum_univ_four]
  module

theorem dual03 (T : Theory) : T.C3 0 3 = skew T T.C1 1 2 := by
  simp [C3, lc03, skew, C1, Fin.sum_univ_four]
  module

theorem dual12 (T : Theory) : T.C3 1 2 = skew T T.C1 0 3 := by
  simp [C3, lc12, skew, C1, Fin.sum_univ_four]
  module

theorem dual13 (T : Theory) : T.C3 1 3 = skew T T.C1 2 0 := by
  simp [C3, lc13, skew, C1, Fin.sum_univ_four]
  module

theorem dual23 (T : Theory) : T.C3 2 3 = skew T T.C1 0 1 := by
  simp [C3, lc23, skew, C1, Fin.sum_univ_four]
  module

#print axioms TraceBalance.dual01
#print axioms TraceBalance.dual02
#print axioms TraceBalance.dual03
#print axioms TraceBalance.dual12
#print axioms TraceBalance.dual13
#print axioms TraceBalance.dual23
end TraceBalance
