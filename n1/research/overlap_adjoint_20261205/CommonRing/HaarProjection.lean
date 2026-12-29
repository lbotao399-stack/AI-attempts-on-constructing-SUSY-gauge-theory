import CommonRing.CommonPart
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Project the common finite angular space by normalized Haar integration after taking a finite part in the radial parameter. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (act : G →* Module.End ℂ E) (hint : ∀ x, Integrable (fun g => act g x) μ)

def commonRotationMean : Module.End ℂ E where
  toFun x := ∫ g, act g x ∂μ
  map_add' x y := by simpa only [map_add] using integral_add (hint x) (hint y)
  map_smul' a x := by
    simp only [map_smul, RingHom.id_apply, integral_smul]

omit [IsProbabilityMeasure μ] in
include hint in
theorem common_rotation_fixed (x : E) (g : G) :
    act g (commonRotationMean μ act hint x) = commonRotationMean μ act hint x := by
  letI := FiniteDimensional.complete ℂ E
  let T : E →L[ℂ] E := ⟨act g, (act g).continuous_of_finiteDimensional⟩
  change T (∫ l, act l x ∂μ) = ∫ l, act l x ∂μ
  rw [← T.integral_comp_comm (hint x)]
  have h : (fun l => T (act l x)) = fun l => act (g*l) x := by
    funext l
    rw [map_mul,Module.End.mul_apply]
    rfl
  exact (congrArg (fun f : G → E => ∫ l, f l ∂μ) h).trans
    (integral_mul_left_eq_self (fun l => act l x) g)

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
include hint in
theorem common_rotation_value (c : FinitePart) (D : ℝ → E) (l : E →ₗ[ℂ] ℂ)
    {z : ℂ} (h : ∀ g, Tendsto (fun t => l (act g (D t))) atTop (𝓝 z)) :
    c.value (fun t => l (commonRotationMean μ act hint (D t))) = z := by
  letI := FiniteDimensional.complete ℂ E
  obtain ⟨x,hx⟩ := common_finite_part c D
  have hh (g : G) : l (act g x) = z :=
    (hx (l.comp (act g))).symm.trans (c.limit (h g))
  refine (hx (l.comp (commonRotationMean μ act hint))).trans ?_
  let T : E →L[ℂ] ℂ := ⟨l, l.continuous_of_finiteDimensional⟩
  change T (∫ g, act g x ∂μ) = z
  rw [← T.integral_comp_comm (hint x)]
  change (∫ g, l (act g x) ∂μ) = z
  simp [hh]

#print axioms XuGap.NativeSchwartz.commonRotationMean
#print axioms XuGap.NativeSchwartz.common_rotation_fixed
#print axioms XuGap.NativeSchwartz.common_rotation_value
end XuGap.NativeSchwartz
