import D4Bridge.DyadicSector

/-! The two low-band estimates for a physical label and its conjugate
are one estimate. Neither label has to be symmetric. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

theorem physical_conjugate (E : ℝ) (x : Momentum) :
    physicalPoint (X.fields.form (X.fields.conjugate a)) E x =
      (physicalPoint (X.fields.form a) E x).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,physicalPoint_element,X.fields.adjoint,
    ← physicalPoint_element]
  exact inner_conj_symm _ _

theorem dual_power (ha : FifthBound (X.fields.form a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, 0 < E → E ≤ 1/8 →
      ‖physicalPoint (X.fields.form a) E 0‖ ≤ C * E^(5:ℝ) ∧
      ‖physicalPoint (X.fields.form (X.fields.conjugate a)) E 0‖ ≤ C * E^(5:ℝ) := by
  obtain ⟨B,n,g⟩ := ha.growth
  refine ⟨B,g.constant,?_⟩
  intro E hE h
  rw [physical_conjugate,ContinuousLinearMap.adjoint.norm_map]
  exact ⟨g.low E hE (by linarith),g.low E hE (by linarith)⟩

#print axioms XuGap.NativeSchwartz.physical_conjugate
#print axioms XuGap.NativeSchwartz.dual_power
end XuGap.NativeSchwartz
