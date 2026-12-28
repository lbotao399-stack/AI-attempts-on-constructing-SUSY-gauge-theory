import XuGap.PhysicalPoint
import XuGap.ExtremalSpan
import XuGap.DottedSpin

/-!
# Extremal evaluations of the higher dotted terms

Use the actual component maps of the left-scalar, dotted-spin
decomposition of the projected primitive. There is no condition on
other fields with the same right Casimir but other left spins.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

def MultipletChart.oddTop (C : MultipletChart Z F) (j : ℝ) (f : V) :=
  ∃ (u v : WeylPair) (T : SpinFrame Z u v) (w : V), C.HasParity true w ∧ T.component C j f w

def MultipletChart.dottedTerm (C : MultipletChart Z F) (k : ℕ) (f : V) :=
  ∃ (D : SpinSlots 1 (2*k+4) →ₗ[ℂ] V) (U : Set ℂ),
    IsOpen U ∧ U.Nonempty ∧ f ∈ LinearMap.range D ∧
      ∀ z ∈ U, C.oddTop (k+3/2) (D (extremal 1 (2*k+4) z))

theorem MultipletChart.dottedTerm.high {k : ℕ} (h : C.dottedTerm k f) :
    C.full f ∈ oddPrimitives Z := by
  obtain ⟨D,U,ho,hu,⟨i,rfl⟩,e⟩ := h
  have k₀ := extremal_span 1 (2*k+4) ho hu
  have t : Submodule.span ℂ (extremal 1 (2*k+4) '' U) ≤
      (oddPrimitives Z).comap (C.full.comp D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,v,T,w,hg,hw⟩ := e z hz
    exact hw.high hg (le_add_of_nonneg_left (by positivity))
  exact t (show i ∈ Submodule.span ℂ (extremal 1 (2*k+4) '' U) from
    k₀.symm ▸ Submodule.mem_top)

theorem DottedFrame.odd_terms {D : DottedSpin V WeylPair} {q : Module.End ℂ V}
    (g : DottedFrame D u q) (a : V)
    (h : ∀ k, C.dottedTerm k (g.act (D.component k a))) :
    C.full (g.higher a) ∈ oddPrimitives Z := by
  obtain ⟨L,k⟩ := D.finite a
  rw [DottedFrame.higher,DottedFrame.Y,k,map_add,g.column,map_sum,add_sub_cancel_left,map_sum]
  exact Submodule.sum_mem _ (fun i _ => (h i).high)

#print axioms XuGap.MultipletChart.dottedTerm.high
#print axioms XuGap.DottedFrame.odd_terms

end XuGap
