import FrozenLog.Profile

/-! The argument of the physical cutoff is the three-color Euclidean square. The estimates for Frechet derivatives use the maximum norm on the three coordinates. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

theorem norm_square (a : Fin 3 → ℝ) : ‖a‖^2 ≤ square a := by
  have h : ‖a‖ ≤ Real.sqrt (square a) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (a j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (square_nn _))

theorem square_norm (a : Fin 3 → ℝ) : square a ≤ 3*‖a‖^2 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i => a i ^ 2)
    (g := fun _ => ‖a‖^2) (fun i _ => ?_)).trans_eq (by simp)
  rw [← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) _

theorem of_square (hc : 0 ≤ c) (q : square a ≤ c^2) : ‖a‖ ≤ c :=
  le_of_sq_le_sq ((norm_square a).trans q) hc

theorem ratio (a : Fin 3 → ℝ) (t c : ℝ) :
    square (t⁻¹ • a) / c^2 = square a / (c*t)^2 := by
  rw [square_scale,mul_pow,inv_pow]
  ring

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.norm_square
#print axioms XuGap.FrozenLog.square_norm
#print axioms XuGap.FrozenLog.of_square
#print axioms XuGap.FrozenLog.ratio
