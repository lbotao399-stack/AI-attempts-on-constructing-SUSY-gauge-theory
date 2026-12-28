import D4Bridge.RatioCrop
import XuGap.ActualFixedTransferTimeUndo
import XuGap.ScaledLorentz
import XuGap.ReadScale

/-! The dual time direction of the adapted boost only sees a bounded part of the transfer. This uses the original phase relation for every real time. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {A : LorentzAction S Λ} {τ L d E b s R : ℝ} {e : GapScale}
    (P : AdaptedBoost A τ)
def ratioTime (e : GapScale) := (A.position P.g).symm ((e:ℝ)⁻¹ • axis 0)

theorem ratioTime_pair (e : GapScale) (k : Momentum) :
    ⟪ratioTime P e,k⟫_ℝ = (e:ℝ)⁻¹ * boostTime τ (P.axes k) := by
  have ha : A.position P.g (ratioTime P e) = (e:ℝ)⁻¹ • axis 0 :=
    (A.position P.g).apply_symm_apply _
  have hv (p : FourMomentum) : ⟪axis 0,jointVector p⟫_ℝ = p.1 := by
    rw [jointVector_pair,show splitPosition (axis 0) = (1,0) from rfl]
    simp
  apply timePhase_injective
  funext t
  have h := A.dual P.g (t • ratioTime P e) (splitPosition k)
  rw [map_smul,ha,P.map,← scaled_phase,← scaled_phase,joint_split,
    offsetPhase,offsetPhase,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_left,hv] at h
  exact h.symm

theorem ratioTime_band (e : GapScale) (ht : 0 < τ) (hu : τ ≤ 1) {k : Momentum}
    (hk : ‖k‖ ≤ R*(τ*e)) : |⟪ratioTime P e,k⟫_ℝ| ≤ R := by
  have he := e.property.1
  rw [ratioTime_pair,abs_mul,abs_of_pos (inv_pos.mpr he)]
  have h : ‖P.axes k‖ ≤ R*(τ*e) := (P.axes.norm_map k).le.trans hk
  refine (mul_le_mul_of_nonneg_left (actualTransferBoost_time τ ht hu h)
    (inv_pos.mpr he).le).trans ?_
  exact le_of_eq (by field_simp; exact Or.inl (mul_comm _ _))

theorem ratio_support (e : GapScale) (ht : 0 < τ) (hu : τ ≤ 1)
    {f : 𝓢(Momentum,ℂ)} (h : ∀ k, f k ≠ 0 → ‖k‖ ≤ R)
    (k : Momentum) (hk : f ((τ*(e:ℝ))⁻¹ • k) ≠ 0) :
    |⟪ratioTime P e,k⟫_ℝ| ≤ R := by
  apply ratioTime_band P e ht hu
  have t := h _ hk
  have hp := mul_pos ht e.property.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at t
  exact (div_le_iff₀ hp).mp t

theorem slice_physical (S : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H)
    (f : 𝓢(Momentum,ℂ)) (s E : ℝ) :
    shellRead f (s*E) (sliceTranslate S e D E) =
      shellRead f ((s*E)*e) (S.moving (D E) (E*e) 1) := by
  rw [shellRead,shellRead]
  apply integral_congr_ae
  filter_upwards with x
  rw [sliceTranslate,JointSpectrum.moving,JointSpectrum.moving,one_smul,
    shellShift_units,mul_assoc s E]

#print axioms XuGap.NativeSchwartz.ratioTime
#print axioms XuGap.NativeSchwartz.ratioTime_pair
#print axioms XuGap.NativeSchwartz.ratioTime_band
#print axioms XuGap.NativeSchwartz.ratio_support
#print axioms XuGap.NativeSchwartz.slice_physical
end XuGap.NativeSchwartz
