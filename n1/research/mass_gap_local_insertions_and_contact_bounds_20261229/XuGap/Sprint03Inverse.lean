import XuGap.Sprint03Tube
import Mathlib.Analysis.SpecificLimits.Basic

/-! A dyadic proof for the unsmoothed inverse, including Bochner integrability.
All estimates concern one measure, which need not be a probability measure. -/
noncomputable section
open MeasureTheory Filter Set
namespace XuGap.Sprint03

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G r : Ω → ℝ}

theorem inverse_on_set (hg : Integrable G μ) (hp : ∀ x, 0 ≤ G x)
    (hr : Measurable r) (hn : ∀ x, 0 ≤ r x)
    {S : Set Ω} (hm : MeasurableSet S) {d : ℝ} (hd : 0 < d)
    (hb : ∀ x ∈ S, r x = 0 ∨ d ≤ r x) :
    IntegrableOn (fun x => G x / r x) S μ ∧
      (∫ x in S, G x / r x ∂μ) ≤ (∫ x in S, G x ∂μ) / d := by
  have hn' : ∀ x, 0 ≤ G x / r x := fun x => div_nonneg (hp x) (hn x)
  have hle : ∀ x ∈ S, G x / r x ≤ G x / d := by
    intro x hx
    rcases hb x hx with h|h
    · rw [h, div_zero]
      exact div_nonneg (hp x) hd.le
    exact div_le_div_of_nonneg_left (hp x) hd h
  have hi : IntegrableOn (fun x => G x / r x) S μ := by
    refine Integrable.mono' (hg.restrict.div_const d)
      (hg.restrict.aemeasurable.div hr.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn' x)]
    exact hle x hx
  refine ⟨hi, ?_⟩
  rw [← integral_div]
  exact setIntegral_mono_on hi (hg.restrict.div_const d) hm hle

/-- Quadratic tube control gives a linear first-moment tail, with an
explicit bound at every truncation radius. -/
theorem inverse_tail (hg : Integrable G μ) (hp : ∀ x, 0 ≤ G x)
    (hr : Measurable r) (hn : ∀ x, 0 ≤ r x)
    {Q : ℝ} (tubePrice : ∀ s : ℝ, 0 < s → (∫ x in {x | r x ≤ s}, G x ∂μ) ≤ Q * s ^ 2)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x => G x / r x) {x | 0 < r x ∧ r x ≤ R} μ ∧
      (∫ x in {x | 0 < r x ∧ r x ≤ R}, G x / r x ∂μ) ≤ 4 * Q * R := by
  let d := fun n : ℕ => (1 / 2 : ℝ) ^ n * R
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hstep (n : ℕ) : d (n+1) = d n / 2 := by unfold d; rw [pow_succ]; ring
  let S := fun n : ℕ => {x | d (n+1) < r x ∧ r x ≤ d n}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt measurable_const hr).inter (measurableSet_le hr measurable_const)
  have hanti : Antitone d := fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hR.le
  have hdj : Pairwise (Function.onFun Disjoint S) := by
    have aux (m n : ℕ) (h : m < n) : Disjoint (S m) (S n) := by
      refine disjoint_left.mpr (fun x hx hy => ?_)
      exact (not_lt.mpr (hy.2.trans (hanti h))) hx.1
    intro m n h
    exact (lt_or_gt_of_ne h).elim (aux m n) (fun l => (aux n m l).symm)
  have cover : {x | 0 < r x ∧ r x ≤ R} = ⋃ n, S n := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos h hR)
        ((div_le_iff₀ hR).mpr (by simpa using h')) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      exact ⟨n, (lt_div_iff₀ hR).mp h₁, (div_le_iff₀ hR).mp h₂⟩
    rintro ⟨n, h₁, h₂⟩
    exact ⟨(hd _).trans h₁, h₂.trans (by simpa [d] using hanti (Nat.zero_le n))⟩
  have he (n : ℕ) := inverse_on_set hg hp hr hn (hm n) (hd (n+1))
    (fun _ hx => Or.inr hx.1.le)
  let f := fun x => G x / r x
  have hf (x) : 0 ≤ f x := div_nonneg (hp x) (hn x)
  have cost (n : ℕ) : (∫ x in S n, f x ∂μ) ≤ 2 * Q * R * (1 / 2 : ℝ) ^ n := by
    have hi : (∫ x in S n, G x ∂μ) ≤ Q * d n ^ 2 :=
      (setIntegral_mono_set hg.integrableOn (Eventually.of_forall hp)
        (Eventually.of_forall fun _ hx => hx.2)).trans (tubePrice _ (hd n))
    refine (he n).2.trans ((div_le_div_of_nonneg_right hi (hd _).le).trans ?_)
    rw [hstep]
    apply le_of_eq
    apply (div_eq_iff (half_pos (hd n)).ne').mpr
    unfold d
    ring
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (2 * Q * R)
  have summ : Summable (fun n => ∫ x in S n, f x ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg hf) cost hs.summable
  have hi : IntegrableOn f (⋃ n, S n) μ := by
    apply integrableOn_iUnion_of_summable_integral_norm (f := f) (fun n => (he n).1)
    have hnrm (x : Ω) : ‖f x‖ = f x := by rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
    simp_rw [hnrm]
    exact summ
  rw [cover]
  refine ⟨hi, ?_⟩
  rw [integral_iUnion hm hdj hi]
  refine (summ.tsum_le_tsum cost hs.summable).trans ?_
  rw [hs.tsum_eq]
  exact le_of_eq (by ring)

theorem inverse_L1 (hg : Integrable G μ) (hp : ∀ x, 0 ≤ G x)
    (hr : Measurable r) (hn : ∀ x, 0 ≤ r x)
    {Q : ℝ} (tubePrice : ∀ s : ℝ, 0 < s → (∫ x in {x | r x ≤ s}, G x ∂μ) ≤ Q * s ^ 2)
    {R : ℝ} (hR : 0 < R) :
    Integrable (fun x => G x / r x) μ ∧
      (∫ x, G x / r x ∂μ) ≤ 4 * Q * R + (∫ x, G x ∂μ) / R := by
  let S := {x | 0 < r x ∧ r x ≤ R}
  have hm : MeasurableSet S :=
    (measurableSet_lt measurable_const hr).inter (measurableSet_le hr measurable_const)
  obtain ⟨h₁, h₂⟩ := inverse_tail hg hp hr hn tubePrice hR
  obtain ⟨h₃, h₄⟩ := inverse_on_set hg hp hr hn hm.compl hR (by
    intro x hx
    rcases (hn x).eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (le_of_not_ge (fun h' => hx ⟨h, h'⟩)))
  have hi : Integrable (fun x => G x / r x) μ := by
    apply integrableOn_univ.mp
    rw [← union_compl_self S]
    exact h₁.union h₃
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl hm hi]
  exact add_le_add h₂ (h₄.trans (div_le_div_of_nonneg_right
    (setIntegral_le_integral hg (Eventually.of_forall hp)) hR.le))

end XuGap.Sprint03
#print axioms XuGap.Sprint03.inverse_on_set
#print axioms XuGap.Sprint03.inverse_tail
#print axioms XuGap.Sprint03.inverse_L1
