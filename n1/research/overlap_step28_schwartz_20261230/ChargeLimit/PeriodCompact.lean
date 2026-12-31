import ChargeLimit.PeriodVariation
import Mathlib.Analysis.Complex.Basic

/-! One extraction for all arities, labels and points of the
open configuration sets. Only countably many pointwise
bounds are used. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign

def Limited (f : ℕ → ℂ) := ∃ M : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ M

theorem bounded_list {J : Type} [Countable J] {F : J → ℕ → ℂ} (h : ∀ j, Limited (F j)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j, CauchySeq (F j ∘ i) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat J
  let G (k : ℕ) (u : ℕ → ℕ) :=
    ∀ j, e j = k → ∃ z, Tendsto (F j ∘ u) atTop (𝓝 z)
  have hav (k : ℕ) (u : Run) : ∃ v : Run, G k (u.val ∘ v.val) := by
    by_cases hk : k ∈ range e
    · obtain ⟨j,rfl⟩ := hk
      obtain ⟨M,hM⟩ := h j
      have hb : ∀ᶠ n in atTop, F j (u.val n) ∈ Metric.closedBall (0:ℂ) M := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using u.property.tendsto_atTop.eventually hM
      obtain ⟨z,_,i,hi,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq'
        (x := F j ∘ u.val) hb.frequently
      refine ⟨⟨i,hi⟩,fun l hl => ?_⟩
      rw [he hl]
      exact ⟨z,ht⟩
    exact ⟨⟨id,strictMono_id⟩,fun j hj => False.elim (hk ⟨j,hj⟩)⟩
  have hkeep (k : ℕ) (u v : ℕ → ℕ) (hr : Retains u v) (hu : G k u) : G k v := by
    intro j hj
    obtain ⟨z,hz⟩ := hu j hj
    exact ⟨z,hr.limit (F j) hz⟩
  obtain ⟨i,hi,ht⟩ := diagonal_runs G hav hkeep
  refine ⟨i,hi,fun j => ?_⟩
  obtain ⟨z,hz⟩ := ht (e j) j rfl
  exact hz.cauchySeq

variable {X : Type} [TopologicalSpace X] {s : Set X} {F : ℕ → X → ℂ}

structure CompactTest (F : ℕ → X → ℂ) (s : Set X) : Prop where
  control : Oscillation F s
  bounds : ∃ d, d ⊆ s ∧ d.Countable ∧ s ⊆ closure d ∧ ∀ x ∈ d, Limited (fun n => F n x)

theorem CompactTest.of_bounds [TopologicalSpace.SeparableSpace s] (h : Oscillation F s)
    (hb : ∀ x ∈ s, Limited (fun n => F n x)) : CompactTest F s := by
  obtain ⟨t,ht,hd⟩ := TopologicalSpace.exists_countable_dense s
  refine ⟨h,Subtype.val '' t,Subtype.coe_image_subset _ _,ht.image Subtype.val,?_,
    fun x hx => hb x (Subtype.coe_image_subset s t hx)⟩
  intro x hx
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x,hx⟩,hd _,rfl⟩

theorem extract {I : Type} [Countable I] {X : I → Type} [∀ i, TopologicalSpace (X i)]
    {s : ∀ i, Set (X i)} {F : ∀ i, ℕ → X i → ℂ} (h : ∀ i, CompactTest (F i) (s i)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ i, ContinuousOn (value (F i ∘ j)) (s i) ∧
      TendstoLocallyUniformlyOn (F i ∘ j) (value (F i ∘ j)) atTop (s i) := by
  choose d hd hc hs hb using fun i => (h i).bounds
  letI (i : I) : Countable (d i) := (hc i).to_subtype
  let g (a : Σ i, ↥(d i)) (n : ℕ) := F a.1 n a.2
  obtain ⟨j,hj,ht⟩ := bounded_list (F := g) (fun a => hb _ _ a.2.property)
  refine ⟨j,hj,fun i => ?_⟩
  have ho := (h i).control.further hj
  exact ho.uniform (ho.cauchy (hd i) (hs i) (fun x hx => ht ⟨i,⟨x,hx⟩⟩))

end ChargeLimit.Heat.Period
