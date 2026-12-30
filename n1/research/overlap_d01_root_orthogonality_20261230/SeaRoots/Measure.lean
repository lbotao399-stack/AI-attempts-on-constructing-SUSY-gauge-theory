import SeaRoots.Site

/-! The original product law is invariant under arbitrary site-dependent frames. Both factors use normalized Haar on the original fundamental group. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

theorem right_haar (v : SU2) : MeasurePreserving (fun u => u * v) gaugeHaar gaugeHaar := by
  have h : Measurable (fun u => u * v) := (continuous_id.mul continuous_const).measurable
  haveI : IsProbabilityMeasure (Measure.map (fun u => u * v) gaugeHaar) :=
    isProbabilityMeasure_map h.aemeasurable
  exact ⟨h,ActualSU2HaarU01.haar_unique _⟩

theorem two_sided (g h : SU2) :
    MeasurePreserving (fun u => g * u * h) gaugeHaar gaugeHaar :=
  (right_haar h).comp (measurePreserving_mul_left gaugeHaar g)

theorem product_law (g : Frames n) :
    MeasurePreserving (gauge g) (linkMeasure n) (linkMeasure n) :=
  measurePreserving_pi (fun _ : Link n => gaugeHaar) (fun _ => gaugeHaar)
    (f := fun e u => g e.1 * u * (g (advance e.1 e.2))⁻¹)
    (fun _ => two_sided _ _)

theorem gauge_undo (g : Frames n) (U : Config n) : gauge g⁻¹ (gauge g U) = U := by
  funext e
  simp only [gauge,Pi.inv_apply,inv_inv,← mul_assoc,inv_mul_cancel,one_mul]
  simp [mul_assoc]

def change (g : Frames n) : Config n ≃ᵐ Config n where
  toFun := gauge g
  invFun := gauge g⁻¹
  left_inv := gauge_undo g
  right_inv := by simpa using gauge_undo g⁻¹
  measurable_toFun := (product_law g).measurable
  measurable_invFun := (product_law g⁻¹).measurable

theorem gauge_integral (g : Frames n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) : (∫ U, f (gauge g U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n :=
  (product_law g).integral_comp (change g).measurableEmbedding f

#print axioms XuGap.SeaRoots.right_haar
#print axioms XuGap.SeaRoots.two_sided
#print axioms XuGap.SeaRoots.product_law
#print axioms XuGap.SeaRoots.gauge_undo
#print axioms XuGap.SeaRoots.change
#print axioms XuGap.SeaRoots.gauge_integral

end XuGap.SeaRoots
