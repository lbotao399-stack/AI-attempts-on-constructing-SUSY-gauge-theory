import ReadingFit.Wilson
import ReadingFit.Box

/-! Smooth real dispersion and centered box at every point. The formula for the box uses no inverse on its zero set. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

theorem coord (q : Vector4) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun x : Vector4 => x μ) q :=
  contDiffAt_pi.mp (show ContDiffAt ℝ ∞ (id : Vector4 → Vector4) q from contDiffAt_id) μ

def cover (M : ℕ) (q : Vector4) := ∏ μ, box M (q μ)

theorem cover_zero (M : ℕ) [NeZero M] : cover M 0 = 1 := by simp [cover,box_zero]

theorem smooth_cover (M : ℕ) (q : Vector4) : ContDiffAt ℝ ∞ (cover M) q := by
  have b (i : Fin 4) : ContDiffAt ℝ ∞ (fun q : Vector4 => box M (q i)) q := by
    unfold box
    simp only [div_eq_mul_inv]
    apply ContDiffAt.mul _ contDiffAt_const
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.cos
    exact (contDiffAt_const.mul (coord q i)).mul contDiffAt_const
  unfold cover
  simp only [Fin.prod_univ_four]
  exact (((b 0).mul (b 1)).mul (b 2)).mul (b 3)

theorem smooth_k (q : Vector4) : ContDiffAt ℝ ∞ kappa q := by
  unfold kappa
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.sum
  intro μ _
  apply ContDiffAt.sub contDiffAt_const
  apply ContDiffAt.cos
  exact coord q μ

theorem smooth_omega (q : Vector4) : ContDiffAt ℝ ∞ omegaW q := by
  have r : ContDiffAt ℝ ∞ rad q := by
    unfold rad sq
    apply ContDiffAt.add ((smooth_k q).pow _)
    apply ContDiffAt.sum
    intro μ _
    apply ContDiffAt.pow
    apply ContDiffAt.sin
    exact coord q μ
  exact r.sqrt (ne_of_gt (zero_lt_one.trans_le (rad_ge q)))

theorem k_zero : kappa 0 = -1 := by simp [kappa]

theorem omega_zero : omegaW 0 = 1 := by
  simp [omegaW,rad,sq,k_zero]

theorem identity_W (q : Vector4) :
    (omegaW q + kappa q) * (omegaW q - kappa q) = sq (fun μ => sin (q μ)) := by
  rw [← sq_sub_sq,omega_sq,rad]
  ring

end ReadingFit

#print axioms ReadingFit.coord
#print axioms ReadingFit.cover_zero
#print axioms ReadingFit.smooth_cover
#print axioms ReadingFit.smooth_k
#print axioms ReadingFit.smooth_omega
#print axioms ReadingFit.k_zero
#print axioms ReadingFit.omega_zero
#print axioms ReadingFit.identity_W
