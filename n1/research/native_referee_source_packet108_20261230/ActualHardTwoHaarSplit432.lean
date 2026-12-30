import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Fintype.Prod
noncomputable section
namespace ActualHardTwoHaarSplit432
open MeasureTheory Set
open scoped BigOperators
variable {I X : Type} [Fintype I] [MeasurableSpace X]
variable {ρ : Measure X} [IsProbabilityMeasure ρ]

/-- Actual link class tag from the hard-two plane is 0 shared
boundary, 1 lower slab, 2 upper slab. Sample three independent
copies of the finite probability product, keeping each link once.
Unused coordinates integrate to one. -/
def stitch3 (tag : I→Fin 3) (z : (I→X) × ((I→X) × (I→X))) : I→X :=
  fun i => if tag i=0 then z.1 i else if tag i=1 then z.2.1 i else z.2.2 i

omit [Fintype I] in
theorem stitch3_measurable (tag : I→Fin 3) : Measurable (stitch3 (X:=X) tag) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h0 : tag i=0
  · simpa only [stitch3,if_pos h0,Function.comp_def] using
      (measurable_pi_apply i (X:=fun _ : I=>X)).comp
        (measurable_fst (β:=(I→X)×(I→X)))
  · by_cases h1 : tag i=1
    · simpa only [stitch3,if_neg h0,if_pos h1,Function.comp_def] using
        (measurable_pi_apply i (X:=fun _ : I=>X)).comp
          ((measurable_fst (β:=I→X)).comp (measurable_snd (α:=I→X)))
    · simpa only [stitch3,if_neg h0,if_neg h1,Function.comp_def] using
        (measurable_pi_apply i (X:=fun _ : I=>X)).comp
          ((measurable_snd (α:=I→X)).comp (measurable_snd (α:=I→X)))

/-- Exact product Haar probability law, with no conditioning on
a fixed boundary value of measure zero. -/
theorem stitch3_law (tag : I→Fin 3) :
    let m := Measure.pi (fun _ : I => ρ)
    MeasurePreserving (stitch3 (X:=X) tag) (m.prod (m.prod m)) m := by
  refine ⟨stitch3_measurable tag, (Measure.pi_eq fun s hs=>?_).symm⟩
  let u (i : I) := if tag i=0 then s i else univ
  let v (i : I) := if tag i=1 then s i else univ
  let w (i : I) := if tag i=2 then s i else univ
  have htag (i : I) : tag i=0 ∨ tag i=1 ∨ tag i=2 := by omega
  have e : stitch3 (X:=X) tag ⁻¹' univ.pi s =
      (univ.pi u) ×ˢ ((univ.pi v) ×ˢ (univ.pi w)) := by
    ext z
    simp only [mem_preimage,mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro i
        by_cases hi : tag i=0
        · simpa [stitch3,u,hi] using h i
        · simp [u,hi]
      · intro i
        by_cases hi : tag i=1
        · have h0 : tag i≠0 := by omega
          simpa [stitch3,v,hi,h0] using h i
        · simp [v,hi]
      · intro i
        by_cases hi : tag i=2
        · have h0 : tag i≠0 := by omega
          have h1 : tag i≠1 := by omega
          simpa [stitch3,w,hi,h0,h1] using h i
        · simp [w,hi]
    · rintro ⟨hu,hv,hw⟩ i
      rcases htag i with hi|hi|hi
      · simpa [stitch3,u,hi] using hu i
      · have h0 : tag i≠0 := by omega
        simpa [stitch3,v,hi,h0] using hv i
      · have h0 : tag i≠0 := by omega
        have h1 : tag i≠1 := by omega
        simpa [stitch3,w,hi,h0,h1] using hw i
  rw [Measure.map_apply (stitch3_measurable tag) (MeasurableSet.univ_pi hs),e,
      Measure.prod_prod,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,
      Measure.pi_pi,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases htag i with hi|hi|hi <;> simp [u,v,w,hi]

/-- Whole actual finite kernel integral (including bounded Borel
word coefficients) after independent shared/lower/upper link draws.
No conditional density or pointwise vacuum is divided. -/
theorem stitch3_integral (tag : I→Fin 3) (F : (I→X)→ℂ)
    (hF : Integrable F (Measure.pi (fun _ : I=>ρ))) :
    let m := Measure.pi (fun _ : I=>ρ)
    (∫ g, ∫ x, ∫ y, F (stitch3 tag (g,x,y)) ∂m ∂m ∂m) =
      ∫ z, F z ∂m := by
  let m := Measure.pi (fun _ : I=>ρ)
  let T := stitch3 (X:=X) tag
  have hT : MeasurePreserving T (m.prod (m.prod m)) m := stitch3_law tag
  have hcomp : Integrable (F ∘ T) (m.prod (m.prod m)) :=
    hT.integrable_comp_of_integrable hF
  have hmap : (∫ z, (F ∘ T) z ∂m.prod (m.prod m)) = ∫ z,F z ∂m := by
    have hf : AEStronglyMeasurable F (Measure.map T (m.prod (m.prod m))) := by
      rw [hT.map_eq]
      exact hF.aestronglyMeasurable
    have h := (integral_map hT.measurable.aemeasurable hf).symm
    rw [hT.map_eq] at h
    exact h
  have his : (∫ z, (F ∘ T) z ∂m.prod (m.prod m)) =
      ∫ g, ∫ xy, (F ∘ T) (g,xy) ∂m.prod m ∂m :=
    integral_prod _ hcomp
  change (∫ g, ∫ x, ∫ y, (F ∘ T) (g,x,y) ∂m ∂m ∂m) = ∫ z,F z ∂m
  rw [← hmap,his]
  apply integral_congr_ae
  filter_upwards [hcomp.prod_right_ae] with g hg
  exact (integral_prod _ hg).symm

#print axioms ActualHardTwoHaarSplit432.stitch3_measurable
#print axioms ActualHardTwoHaarSplit432.stitch3_law
#print axioms ActualHardTwoHaarSplit432.stitch3_integral
end ActualHardTwoHaarSplit432
