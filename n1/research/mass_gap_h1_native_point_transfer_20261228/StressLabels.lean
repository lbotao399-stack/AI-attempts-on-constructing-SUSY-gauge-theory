import D4Bridge.EvenStress
import D4Bridge.CurrentReality
import D4Bridge.MeasuredCircles

/-! Read the stress observable in the chart itself. Both choices of
Hodge phase give the same tested tensor. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

def stressLabel (C : MultipletChart Z F) (κ : ℝ) (p : TripleIndex) : ι :=
  C.label false (stressReading F κ Complex.I p)

theorem same_phase {κ : ℝ} (hk : κ ≠ 0) {l : ℂ} (hl : l = Complex.I ∨ l = -Complex.I)
    (p : TripleIndex) : stressReading F κ l p = stressReading F κ Complex.I p := by
  have f : hookCoeff κ l * l = hookCoeff κ Complex.I * Complex.I := by
    apply mul_left_cancel₀ (show (2*(κ:ℂ)) ≠ 0 from
      mul_ne_zero two_ne_zero (by exact_mod_cast hk))
    rw [← mul_assoc,← mul_assoc,(hookCoeff_both hk hl).1,(hookCoeff_both hk (.inl rfl)).1]
  have g : F.rawTensor (fzStress F κ) κ l =
      F.rawTensor (fzStress F κ) κ Complex.I := by
    funext x y z
    simp only [PointMultiplet.rawTensor,hookRaw,hookStar,smul_smul,f]
  rw [stressReading,stressReading,PointMultiplet.tensor,PointMultiplet.tensor,g]

theorem stress_matching (C : MultipletChart Z F) (κ : ℝ) (p : TripleIndex) :
    C.represents (stressLabel C κ p) (stressReading F κ Complex.I p) := by
  intro f hf
  have e : C.readTest true f (stressReading F κ Complex.I p) = 0 := by
    simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
      stress_even,smul_zero,zero_add]
  rw [e, add_zero]
  exact C.sample f hf false _

theorem stress_label_real (k : C.realTests) {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (κ : ℝ) (p : TripleIndex) :
    realReading Z (stressLabel C κ p) :=
  real_of_chart k h (stress_matching C κ p)
    (h.tensor (fz_dagger h κ) (.inl rfl) κ _ _ _)

#print axioms XuGap.NativeSchwartz.stressLabel
#print axioms XuGap.NativeSchwartz.same_phase
#print axioms XuGap.NativeSchwartz.stress_matching
#print axioms XuGap.NativeSchwartz.stress_label_real
end XuGap.NativeSchwartz
