import SpinSkew
import VolumeSwap

/-!
# Alternating and trace parts of both improvements
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem tr_up (T : Theory) :
    tr T (up T) = tr T T.Θ - (3/2 : ℂ) • T.divR := by
  simp [tr, up, Fin.sum_univ_four, C1, curl_diag, divR]
  module

theorem tr_down (T : Theory) :
    tr T (down T) = tr T T.Θ + (3/2 : ℂ) • T.divR := by
  simp [tr, down, Fin.sum_univ_four, C1, curl_diag, divR]
  module

theorem skew_up (T : Theory) (i j : Fin 4) :
    skew T (up T) i j = skew T T.Θ i j +
      (1/2 : ℂ) • (skew T T.C1 i j + T.C3 i j) := by
  unfold skew up
  rw [curl_skew T j i]
  module

theorem skew_down (T : Theory) (i j : Fin 4) :
    skew T (down T) i j = skew T T.Θ i j +
      (1/2 : ℂ) • (-skew T T.C1 i j + T.C3 i j) := by
  unfold skew down
  rw [curl_skew T j i]
  module

theorem flip_skew (T : Theory) (W : Fin 4 → Fin 4 → T.L) (i j : Fin 4) :
    skew T W j i = -skew T W i j := by
  simp [skew]

#print axioms TraceBalance.tr_up
#print axioms TraceBalance.tr_down
#print axioms TraceBalance.skew_up
#print axioms TraceBalance.skew_down
#print axioms TraceBalance.flip_skew
end TraceBalance
