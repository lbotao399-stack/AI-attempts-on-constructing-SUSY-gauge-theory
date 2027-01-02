import Su2Spatial.Pressure

/-! Factorization is used only for the product Haar reference. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

variable {I L J : Type} [Fintype I] [Fintype L]

theorem patch_factor (f : I → L) (hf : Function.Injective f)
    (F : (I → SU2) → ℝ) (G : (L → SU2) → ℝ)
    (hG : ∀ U V, (∀ j, j ∉ Set.range f → U j = V j) → G U = G V) :
    (∫ U, F (U ∘ f) * G U ∂Measure.pi (fun _ : L => gaugeHaar)) =
    (∫ W, F W ∂Measure.pi (fun _ : I => gaugeHaar)) *
      ∫ U, G U ∂Measure.pi (fun _ : L => gaugeHaar) := by
  classical
  let A := Set.range f
  letI : Fintype A := Subtype.fintype (· ∈ A)
  let e := Equiv.ofInjective f hf
  let H := fun W : A → SU2 => F (W ∘ e)
  have hH : (∫ W, H W ∂Measure.pi (fun _ : A => gaugeHaar)) =
      ∫ W, F W ∂Measure.pi (fun _ : I => gaugeHaar) := by
    rw [← (measurePreserving_piCongrLeft (fun _ : A => gaugeHaar) e).integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun W => congrArg F ?_)
    funext i
    exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) e W i
  let s := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) (· ∈ A)
  let K := fun y : {j // j ∉ A} → SU2 => G (s.symm (1,y))
  have hK (U : L → SU2) : G U = K (s U).2 := by
    refine hG _ _ fun j hj => ?_
    have ev := congrArg (fun z => z.2 ⟨j,hj⟩) (s.apply_symm_apply (1,(s U).2))
    exact ev.symm
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : L => gaugeHaar) (· ∈ A)
  have hI : (∫ U, G U ∂Measure.pi (fun _ : L => gaugeHaar)) =
      ∫ y, K y ∂Measure.pi (fun _ : {j // j ∉ A} => gaugeHaar) := by
    have hi := integral_prod_mul (μ:=Measure.pi (fun _ : A => gaugeHaar))
      (ν:=Measure.pi (fun _ : {j // j ∉ A} => gaugeHaar)) (fun _ => (1:ℝ)) K
    simp only [one_mul,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hi
    refine Eq.trans ?_ ((hs.integral_comp' (fun z => K z.2)).trans hi)
    exact integral_congr_ae (Eventually.of_forall hK)
  rw [hI,← hH,← integral_prod_mul]
  refine Eq.trans ?_ (hs.integral_comp' (fun z => H z.1 * K z.2))
  exact integral_congr_ae (Eventually.of_forall fun U => congrArg (F (U ∘ f) * ·) (hK U))

theorem patch_product (s : Finset J) (f : J → I → L) (hf : ∀ j, Function.Injective (f j))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, f i x ≠ f j y)
    (F : (I → SU2) → ℝ) :
    (∫ U, ∏ j ∈ s, F (U ∘ f j) ∂Measure.pi (fun _ : L => gaugeHaar)) =
      (∫ W, F W ∂Measure.pi (fun _ : I => gaugeHaar)) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,pow_succ']
    rw [patch_factor (f i) (hf i) F (fun U => ∏ j ∈ s, F (U ∘ f j)),ih]
    · exact fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    · intro U V h
      refine Finset.prod_congr rfl fun j hj => congrArg F ?_
      funext y
      refine h _ ?_
      rintro ⟨x,hx⟩
      exact hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; contradiction) x y hx

end Thermal.Su2Construction
end
