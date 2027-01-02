import TargetLocalNoise.Line

/-! Treat the measured field and its tangent as two columns of a single continuous linear map. They need not be evaluated on the same input direction. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def liftPair (y : X) (D : E →L[ℝ] X) : ℝ × E →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight y + D.comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem pair_apply (y : X) (D : E →L[ℝ] X) (p : ℝ × E) :
    liftPair y D p = p.1 • y + D p.2 := rfl

theorem pair_end (y : X) (D : E →L[ℝ] X) :
    liftPair y D (1,0) = y := by simp [pair_apply]

theorem pair_size {y : X} {D : E →L[ℝ] X} {r : ℝ} (hy : ‖y‖ ≤ r)
    (hd : ‖D‖ ≤ r) : ‖liftPair y D‖ ≤ 2*r := by
  have hr := (norm_nonneg _).trans hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [pair_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,mul_comm ‖p.1‖,two_mul,add_mul]
  exact add_le_add
    (mul_le_mul hy (norm_fst_le p) (norm_nonneg _) hr)
    ((D.le_opNorm _).trans (mul_le_mul hd (norm_snd_le p) (norm_nonneg _) hr))

theorem pair_gap {T D : E →L[ℝ] X} {z : E} {y : X} {d : ℝ}
    (hy : ‖y - T z‖ ≤ d) (hd : ‖D-T‖ ≤ d) :
    ‖liftPair y D - liftPair (T z) T‖ ≤ 2*d := by
  have e : liftPair y D - liftPair (T z) T = liftPair (y - T z) (D-T) := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.1 • y + D p.2) - (p.1 • T z + T p.2) =
      p.1 • (y-T z) + (D p.2 - T p.2)
    rw [smul_sub]
    abel
  rw [e]
  exact pair_size hy hd

end
end TargetLocalNoise

#print axioms TargetLocalNoise.liftPair
#print axioms TargetLocalNoise.pair_apply
#print axioms TargetLocalNoise.pair_end
#print axioms TargetLocalNoise.pair_size
#print axioms TargetLocalNoise.pair_gap
