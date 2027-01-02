import Su2Block.Haar

/-! Bounded Borel coefficient functions on the whole retained gauge space and their exact fiber integrals. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def Bounded (n : ℕ) (f : Config n → ℂ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ U, ‖f U‖ ≤ M

variable {f g : Config n → ℂ}

theorem bounded_continuous (h : Continuous f) : Bounded n f := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable,M,(norm_nonneg _).trans (hM 1 (Set.mem_univ _)),fun U => hM U (Set.mem_univ _)⟩

theorem Bounded.add (hf : Bounded n f) (hg : Bounded n g) : Bounded n (fun U => f U + g U) := by
  obtain ⟨a,M,ha,hM⟩ := hf
  obtain ⟨b,N,hb,hN⟩ := hg
  exact ⟨a.add b,M+N,add_nonneg ha hb,fun U =>
    (norm_add_le _ _).trans (add_le_add (hM U) (hN U))⟩

theorem Bounded.mul (hf : Bounded n f) (hg : Bounded n g) : Bounded n (fun U => f U * g U) := by
  obtain ⟨a,M,ha,hM⟩ := hf
  obtain ⟨b,N,hb,hN⟩ := hg
  exact ⟨a.mul b,M*N,mul_nonneg ha hb,fun U => (norm_mul _ _).le.trans
    (mul_le_mul (hM U) (hN U) (norm_nonneg _) ha)⟩

theorem Bounded.sum {J : Type} (s : Finset J) (f : J → Config n → ℂ)
    (h : ∀ j ∈ s, Bounded n (f j)) : Bounded n (fun U => ∑ j ∈ s, f j U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact bounded_continuous continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded.compose {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hf : Bounded n f) {p : X → Config n} (hp : Measurable p) :
    Integrable (fun x => f (p x)) μ := by
  obtain ⟨a,M,_,h⟩ := hf
  exact (integrable_const M).mono' (a.comp hp).aestronglyMeasurable
    (Eventually.of_forall fun x => h (p x))

theorem Bounded.integrable (hf : Bounded n f) : Integrable f (linkMeasure n) := by
  letI := links_probability n
  exact hf.compose measurable_id

theorem Bounded.slice {F : Config (n*3) → ℂ} (hf : Bounded (n*3) F) (V : Config n) :
    Integrable (fun w => F (rebuild V w)) (fiberHaar n) :=
  hf.compose ((coordinates n).symm.measurable.comp (measurable_id.prodMk measurable_const))

theorem Bounded.fiber {F : Config (n*3) → ℂ} (hf : Bounded (n*3) F) :
    Bounded n (integrateFiber F) := by
  have hi := hf.slice
  obtain ⟨a,M,hM,h⟩ := hf
  have hm := (a.comp (coordinates n).symm.measurable).stronglyMeasurable
  refine ⟨hm.integral_prod_left'.measurable,M,hM,fun V => ?_⟩
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (hi V).norm (integrable_const M) (fun w => h (rebuild V w))).trans_eq
    (by simp)

end XuGap.Su2Construction.Block
end
