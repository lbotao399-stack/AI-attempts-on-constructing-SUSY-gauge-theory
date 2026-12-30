import Mathlib

/-! Independent coordinates can be taken from either of two copies of the product law. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Set
variable {ι G : Type} [Fintype ι] [MeasurableSpace G] {ρ : Measure G} [IsProbabilityMeasure ρ]


def stitch (p : ι → Prop) [DecidablePred p] (u v : ι → G) : ι → G :=
  fun l => if p l then u l else v l

omit [Fintype ι] in
theorem stitch_measurable (p : ι → Prop) [DecidablePred p] :
    Measurable (fun z : (ι → G) × (ι → G) => stitch p z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro l
  by_cases h : p l
  · simpa only [stitch, if_pos h] using (measurable_pi_apply l (X := fun _ : ι => G)).comp
      (measurable_fst (β := ι → G))
  · simpa only [stitch, if_neg h] using (measurable_pi_apply l (X := fun _ : ι => G)).comp
      (measurable_snd (α := ι → G))

theorem stitch_law (p : ι → Prop) [DecidablePred p] :
    let m := Measure.pi (fun _ : ι => ρ)
    MeasurePreserving (fun z : (ι → G) × (ι → G) => stitch p z.1 z.2) (m.prod m) m := by
  refine ⟨stitch_measurable p, (Measure.pi_eq fun s hs => ?_).symm⟩
  let u (i : ι) := if p i then s i else univ
  let v (i : ι) := if p i then univ else s i
  have e : (fun z : (ι → G) × (ι → G) => stitch p z.1 z.2) ⁻¹' univ.pi s =
      (univ.pi u) ×ˢ (univ.pi v) := by
    ext z
    simp only [mem_preimage,mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro h
      constructor <;> intro i
      · unfold u
        split
        · simpa [stitch, *] using h i
        · exact mem_univ _
      · unfold v
        split
        · exact mem_univ _
        · simpa [stitch, *] using h i
    · rintro ⟨h,k⟩ i
      by_cases hi : p i
      · simpa [u, hi, stitch] using h i
      · simpa [v, hi, stitch] using k i
  rw [Measure.map_apply (stitch_measurable p) (MeasurableSet.univ_pi hs), e,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : p i <;> simp [u,v,h]

#print axioms TwistedVacuum.stitch
#print axioms TwistedVacuum.stitch_measurable
#print axioms TwistedVacuum.stitch_law

end TwistedVacuum
end
