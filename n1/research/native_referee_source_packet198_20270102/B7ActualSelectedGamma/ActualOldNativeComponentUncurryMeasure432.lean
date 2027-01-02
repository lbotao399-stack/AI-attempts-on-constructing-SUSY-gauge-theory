import OriginalActualFullIncidentNativeCombined432
namespace Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
section ProductMeasure
variable {C:Type*}[Fintype C]
variable {Fib:C→Type*}[∀c,Fintype (Fib c)]
variable (X:∀c,Fib c→Type*)[∀c i,MeasurableSpace (X c i)]
variable (μ:∀c i,Measure (X c i))[∀c i,SigmaFinite (μ c i)]

/-- Exact dependent finite product measure uncurry, proved on scalar
coordinate rectangles. This handles heterogeneous tag and Haar
fibers without assuming independent interacting fields. -/
theorem actualComponentUncurryMeasure:
    MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi (fun c=>Measure.pi (μ c)))
      (Measure.pi (fun i:(Σc,Fib c)=>μ i.1 i.2)):=by
  classical
  refine ⟨(MeasurableEquiv.piCurry X).symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have he: (MeasurableEquiv.piCurry X).symm ⁻¹' Set.pi Set.univ s=
      Set.pi Set.univ (fun c=>Set.pi Set.univ (fun i=>s ⟨c,i⟩)):=by
    ext x
    simp only [Set.mem_preimage,MeasurableEquiv.coe_piCurry_symm,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h c i; exact h ⟨c,i⟩
    · intro h i; exact h i.1 i.2
  rw [he,Measure.pi_pi]
  simp_rw [Measure.pi_pi,Fintype.prod_sigma]

/-- Original reference product over actually used key fibers. Formula
is exact even for empty fibers (unique empty tuple, unit product).
Fubini uses actual product measures only, never a purported Gaussian
independence before the selected covariance proof. -/
theorem actualComponentReferenceIntegral
    (f:∀c,(∀i:Fib c,X c i)→ℂ):
    (∫x:∀j:(Σc,Fib c),X j.1 j.2,
        ∏c,f c (fun i=>x ⟨c,i⟩) ∂Measure.pi (fun j=>μ j.1 j.2))=
      ∏c,∫y:(∀i:Fib c,X c i),f c y ∂Measure.pi (μ c):=by
  classical
  let g:=fun x:(∀j:(Σc,Fib c),X j.1 j.2)=>∏c,f c (fun i=>x ⟨c,i⟩)
  rw [←(actualComponentUncurryMeasure X μ).integral_comp' g]
  exact integral_fintype_prod_eq_prod (fun c y=>f c y)

end ProductMeasure
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualComponentUncurryMeasure
#print axioms Step17Source.Occupied.HardTwo.actualComponentReferenceIntegral
