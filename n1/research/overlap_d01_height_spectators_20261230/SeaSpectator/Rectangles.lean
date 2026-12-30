import SeaSpectator.Disjoint

/-! The field and the height may be selected jointly. Half lines generate even when the field space is arbitrary. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {X : Type*} [MeasurableSpace X]
variable {S : X → Finset ℝ} {a : X → ℝ → ℂ}

open Set MeasurableSpace

theorem rays_span : IsCountablySpanning (Set.range Iio : Set (Set ℝ)) := by
  refine ⟨fun j => Iio (j:ℝ), fun j => ⟨(j:ℝ),rfl⟩,?_⟩
  exact eq_univ_of_forall (fun x => mem_iUnion.mpr (exists_nat_gt x))

theorem read_bits (h1 : reads S a (fun _ => 1))
    (hl : ∀ b : ℝ, reads S a (fun p => if p.2 < b then 1 else 0))
    (E : Set (X × ℝ)) (he : MeasurableSet E) : reads S a (bit E) := by
  have hr : generateFrom (Set.range Iio) = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm
  refine MeasurableSpace.induction_on_inter (C:=fun T _ => reads S a (bit T))
    (generateFrom_eq_prod (generateFrom_measurableSet (α:=X)) hr
      isCountablySpanning_measurableSet rays_span).symm
    (isPiSystem_measurableSet.prod isPiSystem_Iio) ?_ ?_ ?_ ?_ E he
  · unfold bit
    simpa using read_zero S a
  · rintro _ ⟨F,hf,_,⟨b,rfl⟩,rfl⟩
    have hm : Measurable (bit F) :=
      Measurable.ite (show MeasurableSet F from hf) measurable_const measurable_const
    have hl' := read_scale (hl b) hm
    convert hl' using 1
    funext p
    by_cases hx : p.1 ∈ F <;> simp [bit,hx]
  · intro T _ ht
    rw [bit_compl]
    exact read_difference h1 ht
  · intro T hd _ ht
    exact read_disjoint T hd ht

#print axioms XuGap.SeaSpectator.rays_span
#print axioms XuGap.SeaSpectator.read_bits

end XuGap.SeaSpectator
