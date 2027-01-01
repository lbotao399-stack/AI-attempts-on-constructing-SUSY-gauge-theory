import ReadingFit.Band

/-! Value and derivative in every donor spin entry. The derivative is the same for the two types of averages after multiplication by their own transfer scale. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

variable (M j : ℕ) [NeZero M] (θ : ℝ)

theorem band_entry (p : Vector4) (i k : Fin 4) :
    band M j θ p i k = (1/2:ℂ) * (1:SpinMat) i k +
      (((scalar M j θ p:ℂ) - 1/2) * gradingSpin i k +
      ∑ ν, (vector M j θ p ν:ℂ) * vertex ν i k) := by
  simp only [band,projector,mid,slash,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply]

theorem smooth_entry (e : θ ≠ 0) (i k : Fin 4) :
    ContDiffAt ℝ ∞ (fun p => band M j θ p i k) 0 := by
  simp_rw [band_entry]
  have a : ContDiffAt ℝ ∞ (fun p => (scalar M j θ p:ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (smooth_scalar M j θ e)
  have b (ν : Fin 4) : ContDiffAt ℝ ∞ (fun p => (vector M j θ p ν:ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (smooth_vector M j θ e ν)
  refine ContDiffAt.add contDiffAt_const
    (ContDiffAt.add ((a.sub contDiffAt_const).mul contDiffAt_const) ?_)
  exact ContDiffAt.sum fun ν _ => (b ν).mul contDiffAt_const

theorem first_entry (e : θ ≠ 0) (μ i k : Fin 4) :
    HasDerivAt (fun t => band M j θ (axis μ t) i k)
      (vertex μ i k / (2*(M:ℂ)*θ)) 0 := by
  have r := ((scalar_has M j θ e μ).ofReal_comp.sub_const (1/2:ℂ)).mul_const (gradingSpin i k)
  have s := HasDerivAt.sum (u := Finset.univ) fun (ν : Fin 4) _ =>
    (vector_has M j θ e μ ν).ofReal_comp.mul_const (vertex ν i k)
  have f := (r.add s).const_add ((1/2:ℂ)*(1:SpinMat) i k)
  simp only [band_entry]
  convert f using 1
  simp [apply_ite Complex.ofReal,ite_mul,div_eq_mul_inv,mul_comm]

end ReadingFit

#print axioms ReadingFit.band_entry
#print axioms ReadingFit.smooth_entry
#print axioms ReadingFit.first_entry
