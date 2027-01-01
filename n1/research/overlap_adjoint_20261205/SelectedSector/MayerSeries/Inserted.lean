import MayerSeries.Affine

/-! Absolute convergence with the initial scalar weight retained, before taking the quotient. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851
open Matrix MeasureTheory Sprint19 ActualSelectedGramWindowBinding851
open ActiveLaw (active translate exponent squares Integrated)
open WindowLog (mean energy)
open scoped ENNReal
variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype R]
  (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) {g K : ℝ}
variable (a : Active W Y O g K) (hg : 0 < g)
  {h : (W.active → ℝ) → ℂ}
  (ht : MemLp h (4/3)
    (originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹))

include a ht in
theorem inserted {u : ℝ} (hu : 0 ≤ u) :
    let A := fullSelectedGram W Y
    let C := actualSymCovariance A O
    let w := mean A O (fullSelectedSource W Y)
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    let F := fun t z => factor W Y O g t z * h z
    let v := fun t => u^Finset.card t * ∫ z, ‖F t z‖ ∂ν
    (∀ t, Integrable (F t) ν) ∧ Summable v ∧
      (∑' t, v t) ≤ Real.exp (-energy W Y w / g^2) * (Real.exp
        ((u * Real.exp (2+8*K)) * (Fintype.card W.active * (1/(2*K)/16))) *
          (eLpNorm h (4/3) ν).toReal) := by
  let w := mean (fullSelectedGram W Y) O (fullSelectedSource W Y)
  let c := Real.exp (-energy W Y w / g^2)
  unfold Active at a
  have v := absolute a hu ht
  refine ⟨fun t => ?_,?_,?_⟩
  · simp only [factor,smul_mul_assoc]
    exact (v.1 t).smul c
  · simp only [factor,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      integral_const_mul]
    simp_rw [mul_left_comm (u^_)]
    exact v.2.1.mul_left c
  simp only [factor,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    integral_const_mul]
  simp_rw [mul_left_comm (u^_)]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left v.2.2 (Real.exp_nonneg _)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.inserted
