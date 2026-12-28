import D4Bridge.ChartParity

/-! Compact generation is a condition on measured actions. It allows
different labels, different supported tests and arbitrary finite mixtures
of the two slots. It does not refer to a supersymmetry variation. -/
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

def samplesIn (C : MultipletChart Z F) (O : Set Momentum) :
    Set (Module.End ℂ J.resolution.smooth) :=
  {X | ∃ (p : Bool) (f : SpaceTest) (v : V), HasCompactSupport ⇑f ∧
    tsupport f ⊆ O ∧ X = C.readTest p f v}

def coversTests (C : MultipletChart Z F) : Prop :=
  ∀ (i : ι) (f : SpaceTest), HasCompactSupport ⇑f →
    (Z.fields.smear i f).act ∈ Submodule.span ℂ (samplesIn C (tsupport f))

theorem covered_of_labels (h : Function.Surjective (fun x : Bool × V => C.label x.1 x.2)) :
    coversTests C := by
  intro i f hf
  obtain ⟨⟨p,v⟩,rfl⟩ := h i
  exact Submodule.subset_span ⟨p,f,v,hf,Set.Subset.rfl,(C.sample f hf p v).symm⟩

def gradePart {R : Type*} [Ring R] [Algebra ℂ R] (G : R) (p : Bool) : Module.End ℂ R :=
  (2:ℂ)⁻¹ • (LinearMap.id + if p then -((LinearMap.mulLeft ℂ G).comp (LinearMap.mulRight ℂ G))
    else (LinearMap.mulLeft ℂ G).comp (LinearMap.mulRight ℂ G))

theorem gradePart_eval {R : Type*} [Ring R] [Algebra ℂ R] (G X : R) (p q : Bool)
    (h : G * X * G = if q then -X else X) :
    gradePart G p X = if p = q then X else 0 := by
  rw [mul_assoc] at h
  cases p <;> cases q <;>
    simp [gradePart, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h ⊢ <;>
    rw [h] <;> module

#print axioms XuGap.NativeSchwartz.samplesIn
#print axioms XuGap.NativeSchwartz.coversTests
#print axioms XuGap.NativeSchwartz.covered_of_labels
#print axioms XuGap.NativeSchwartz.gradePart
#print axioms XuGap.NativeSchwartz.gradePart_eval
end XuGap.NativeSchwartz
