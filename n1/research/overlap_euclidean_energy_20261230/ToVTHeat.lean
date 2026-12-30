import ToVTClaim
import ToVTFamily

/-! Both scalar limits of the ordered heat word follow from continuity at
the spatial centers with real times set to zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace OSInsertion

theorem self_limit {X : Type} [MeasureSpace X] [MetricSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [SFinite (volume : Measure X)]
    [IsFiniteMeasureOnCompacts (volume : Measure X)] {C : Set X} {x : X} {r : ℕ → X → ℝ}
    {Z : X × X → ℂ} (k : IsCompact C) (p : Localized C x r) (d : ContinuousOn Z (C ×ˢ C)) :
    Tendsto (fun j => average (fun y => r j y.1 * r j y.2) Z) atTop (𝓝 (Z (x,x))) := by
  have l := limit_avg (k.prod k) (double_localized p) d
  rw [← prod_atTop_atTop_eq] at l
  exact l.comp tendsto_diag

theorem heat_from_tests : HeatFromTests := by
  intro W T n P A V x z raw
  obtain ⟨C,F,Z,k,inside,g,d,q⟩ := raw
  let y := atZero ∘ x
  obtain ⟨f,s,_,t⟩ := family (D := {y}) (C := C) isCompact_singleton
    (singleton_subset_iff.mpr inside)
  obtain ⟨ord,p⟩ := t y (mem_singleton _)
  let h := fun j i => f y i j
  refine ⟨f y,s y,fun Q lift => ?_⟩
  have a := fun j => q Q lift (h j) (ord j)
  constructor
  · refine ⟨Z (y,y),?_⟩
    exact (self_limit k p d).congr fun j => (a j).2.symm
  intro w
  rw [← (g w).2]
  exact (limit_avg k p (g w).1).congr fun j => ((a j).1 w).symm

#print axioms OSInsertion.self_limit
#print axioms OSInsertion.heat_from_tests
end OSInsertion
