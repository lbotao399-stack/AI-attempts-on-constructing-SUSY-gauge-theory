import XuGap.PowerCut
import XuGap.SliceApproxLimit

/-!
# Physical cuts recovered from the two-sided energy-weighted kernel

Use the same kernel for every external energy. Both support and
a polynomial cost follow from the joint spectral calculus.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ}
variable (m : ℕ) (D : H →L[ℂ] H)

def JointSpectrum.restoreAt (c : ℝ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (S.powerCut m c) (S.powerCut m c)

def JointSpectrum.restore : (H →L[ℂ] H) →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  LinearMap.pi (fun c => (S.restoreAt m c).toLinearMap)

theorem JointSpectrum.restore_eq (c : ℝ) :
    S.restore m D c = S.powerCut m c * D * S.powerCut m c := rfl

theorem JointSpectrum.restore_coherent : CoherentSlice S physicalUnit (S.restore m D) := by
  intro b c hb hc
  simp only [physicalUnit,mul_one,compressed,S.restore_eq]
  have h := S.power_family m
  rw [← mul_assoc,← mul_assoc,h.left hb hc,mul_assoc _ _ (S.cut b),h.right hb hc]

theorem JointSpectrum.restore_bound (hc : 0 ≤ c) :
    ‖S.restore m D c‖ ≤ ‖D‖*(1+c)^(m+m) := by
  have h := S.power_cost m hc
  rw [S.restore_eq,pow_add,← mul_assoc,mul_comm ‖D‖]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) h
    (norm_nonneg _) (by positivity))

theorem JointSpectrum.restore_growth :
    SliceGrowth (S.restore m D) (m+m) (‖D‖*2^(m+m)) := by
  refine ⟨by positivity,fun j => ?_⟩
  rw [mul_assoc,← mul_pow]
  exact (S.restore_bound m D (by positivity : 0 ≤ 1+(j:ℝ))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _))

#print axioms XuGap.JointSpectrum.restore_eq
#print axioms XuGap.JointSpectrum.restore_coherent
#print axioms XuGap.JointSpectrum.restore_bound
#print axioms XuGap.JointSpectrum.restore_growth

end XuGap
