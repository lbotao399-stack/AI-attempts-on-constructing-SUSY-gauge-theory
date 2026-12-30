import SdSets

/-!
# Adding measurable coordinates preserves all L² classes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {π : X → Y}

theorem refine_by [IsFiniteMeasure μ] (r : Resolution μ ν π) (κ : X → Z)
    (b : Z → Y) (mk : Measurable κ) (mb : Measurable b) (t : b ∘ κ = π) :
    Resolution μ (μ.map κ) κ := by
  obtain ⟨l,_,W,e,_⟩ := r
  have k : MeasurePreserving κ μ (μ.map κ) := ⟨mk,rfl⟩
  have j : MeasurePreserving b (μ.map κ) ν :=
    ⟨mb,by rw [Measure.map_map mb mk,t,l.map_eq]⟩
  apply resolve k
  intro f
  obtain ⟨g,rfl⟩ := W.surjective f
  refine ⟨Lp.compMeasurePreserving b j g,Lp.ext ?_⟩
  have h := ae_eq_comp mk.aemeasurable (Lp.coeFn_compMeasurePreserving g j)
  have u : (g ∘ b) ∘ κ = g ∘ π := by rw [Function.comp_assoc,t]
  exact ((Lp.coeFn_compMeasurePreserving _ k).trans h).trans (u.symm ▸ (e g).symm)

theorem push_action (σ : X → X) (τ : Y → Y) (s : MeasurePreserving σ μ μ)
    (l : MeasurePreserving π μ ν) (m : Measurable τ) (e : τ ∘ π = π ∘ σ) :
    MeasurePreserving τ ν ν := by
  refine ⟨m,?_⟩
  rw [← l.map_eq,Measure.map_map m l.measurable,e,← Measure.map_map l.measurable s.measurable,
    s.map_eq]

#print axioms StandardSpectrum.refine_by
#print axioms StandardSpectrum.push_action
end StandardSpectrum
