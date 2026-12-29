import ResidualLaw.SeaTelescope

/-! Borel summation on the full product of the changing spectrum.
Fill inactive positions by a prescribed measurable value. Adding a
position sums over a full height once, including the original kernel. -/
noncomputable section
open Finset MeasureTheory
open scoped BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
variable {Ω : Type*} [MeasurableSpace Ω] (H : Ω → Finset ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type} [AddCommMonoid E] [MeasurableSpace E]
    (F : Ω → (ι → ℝ) → E)
    (hF : ∀ z : Ω → ι → ℝ, Measurable z → Measurable fun U => F U (z U))

    (hH : ∀ G : Ω → ℝ → E,
      (∀ s : Ω → ℝ, Measurable s → Measurable fun U => G U (s U)) →
      Measurable fun U => ∑ t ∈ H U, G U t)

def sea_assignment_set (t : Finset ι) (U : Ω) (z : ι → ℝ) (i : ι) : Finset ℝ :=
  if i ∈ t then H U else {z i}

omit [Fintype ι] [MeasurableSpace Ω] in
theorem sea_insert_set (t : Finset ι) (U : Ω) (z : ι → ℝ)
    (i : ι) (hi : i ∉ t) (s : ℝ) :
    Function.update (sea_assignment_set H (insert i t) U z) i {s} =
      sea_assignment_set H t U (Function.update z i s) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [sea_assignment_set,hi]
  · simp [sea_assignment_set,e,Function.update_of_ne e]

include hF hH in
theorem sea_partial_borel (t : Finset ι) (z : Ω → ι → ℝ) (hz : Measurable z) :
    Measurable (fun U =>
      ∑ σ ∈ Fintype.piFinset (sea_assignment_set H t U (z U)), F U σ) := by
  induction t using Finset.induction_on generalizing z with
  | empty =>
    have e (U : Ω) :
        sea_assignment_set H (∅ : Finset ι) U (z U) = fun i => {z U i} := by
      funext i
      simp [sea_assignment_set]
    simp_rw [e,Fintype.piFinset_singleton,Finset.sum_singleton]
    exact hF z hz
  | @insert i t hi ih =>
    let G (U : Ω) (s : ℝ) :=
      ∑ σ ∈ Fintype.piFinset (sea_assignment_set H t U (Function.update (z U) i s)), F U σ
    have e (U : Ω) :
        (∑ σ ∈ Fintype.piFinset (sea_assignment_set H (insert i t) U (z U)), F U σ) =
          ∑ s ∈ H U, G U s := by
      let a := sea_assignment_set H (insert i t) U (z U)
      have ha : a i = H U := by simp [a,sea_assignment_set]
      have h : ∀ σ ∈ Fintype.piFinset a, σ i ∈ H U :=
        fun σ hσ => ha ▸ (Fintype.mem_piFinset.mp hσ i)
      rw [← sum_fiberwise_of_maps_to (g := fun σ => σ i) h]
      refine sum_congr rfl fun s hs => ?_
      rw [← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq a i (ha.symm ▸ hs),
        sea_insert_set H t U (z U) i hi s]
    simp_rw [e]
    apply hH G
    intro s hs
    refine ih (fun U => Function.update (z U) i (s U)) ?_
    apply measurable_pi_lambda
    intro j
    by_cases e : j = i
    · subst j; simpa only [Function.update_self] using hs
    · simpa only [Function.update_of_ne e] using measurable_pi_iff.mp hz j

include hF hH in
theorem sea_joint_borel :
    Measurable (fun U =>
      ∑ σ ∈ Fintype.piFinset (fun _ : ι => H U), F U σ) := by
  have e (U : Ω) :
      sea_assignment_set H (univ : Finset ι) U (fun _ => 0) = fun _ => H U := by
    funext i
    simp [sea_assignment_set]
  have h := sea_partial_borel H F hF hH univ (fun _ _ => 0) measurable_const
  simp_rw [e] at h
  exact h


variable [MeasurableAdd₂ E] [MetricSpace E] [BorelSpace E]

theorem sea_assignment_borel (r : ActualU1FiniteRegulator)
    (F : r.gaugeConfig → (ι → ℝ) → E)
    (hF : ∀ z : r.gaugeConfig → ι → ℝ, Measurable z → Measurable fun U => F U (z U)) :
    Measurable (fun U =>
      ∑ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), F U σ) :=
  sea_joint_borel (heights r) F hF fun _ h => measurable_height_sum r h

#print axioms XuGap.sea_assignment_set
#print axioms XuGap.sea_insert_set
#print axioms XuGap.sea_partial_borel
#print axioms XuGap.sea_joint_borel
#print axioms XuGap.sea_assignment_borel
end XuGap
