import Su2Spatial.ShiftLaw

/-! Uniform absolute continuity of every fixed finite link marginal at
positive mass. The bound holds for every injective placement of the
links and every pair of even periods. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem marginal_cost (I : Type) [Fintype I]
    (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ A : Set (I → SU2), MeasurableSet A →
      (Measure.pi (fun _ : I => gaugeHaar)).real A ≤ Real.exp (-t) →
      ∀ r : FixedRegulator, r.beta = β → ∀ f : I → Link r.geometry.n, Function.Injective f →
        t * (∫ U in (fun U => U ∘ f) ⁻¹' A,
          massWeight r m U / massZ r m ∂linkMeasure r.geometry.n) ≤ K := by
  obtain ⟨C,hC,hb⟩ := pressure_bound β m hm ht
  let k := Fintype.card I * Fintype.card I + 1
  refine ⟨(k:ℝ)*C+1,by positivity,?_⟩
  intro t ht' A ha hr r hβ f hf
  obtain ⟨s,hd,hs⟩ := translate_packing f
  have hsp : 0 < s.card := by
    by_contra! h
    rw [show s.card = 0 by omega,zero_mul] at hs
    exact not_le.mpr (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Site r.geometry.n))) hs
  let g := fun (a : Site r.geometry.n) (i : I) => ((f i).1+a,(f i).2)
  have hg (a) : Function.Injective (g a) := by
    intro i j he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact hf (Prod.ext (add_right_cancel h₁) h₂)
  have hz : (∫ U, massWeight r m U / massZ r m ∂linkMeasure r.geometry.n) = 1 := by
    rw [integral_div,← massZ_eq,div_self (massZ_pos r m hm).ne']
  have hh := packed_tilt s g hg hd ht' ((mass_integrable r m).div_const (massZ r m))
    hz (fun U => div_nonneg (nonnegative_mass_weight r m hm U) (massZ_pos r m hm).le)
    (hb r hβ) ha hr (patch_invariant r m f A ha)
  apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ) by exact_mod_cast hsp)
  apply hh.trans
  have hs' : (Fintype.card (Site r.geometry.n):ℝ) ≤ s.card * (k:ℝ) := by
    exact_mod_cast hs
  rw [mul_add,mul_one,← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hs' hC) _

theorem uniform_borel (I : Type) [Fintype I]
    (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set (I → SU2), MeasurableSet A →
      (Measure.pi (fun _ : I => gaugeHaar)).real A ≤ δ →
      ∀ r : FixedRegulator, r.beta = β → ∀ f : I → Link r.geometry.n, Function.Injective f →
        (∫ U in (fun U => U ∘ f) ⁻¹' A,
          massWeight r m U / massZ r m ∂linkMeasure r.geometry.n) < ε := by
  obtain ⟨K,hK,h⟩ := marginal_cost I β m hm ht
  let t := K / ε + 1
  have hp : 0 < t := by unfold t; positivity
  refine ⟨Real.exp (-t),Real.exp_pos _,?_⟩
  intro A ha hr r hβ f hf
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_of_le_of_lt (h t hp.le A ha hr r hβ f hf)
  rw [show t = K/ε+1 from rfl,add_mul,div_mul_cancel₀ K hε.ne',one_mul]
  exact lt_add_of_pos_right _ hε

end Thermal.Su2Construction
end
