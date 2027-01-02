import WeylTail.Stages

/-! On each actual lattice the inverse moment is continuous at the shrinking endpoint. The zero-height stratum contributes zero without a gap hypothesis. -/
namespace XuGap.WeylTail
noncomputable section
open scoped BigOperators

section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open WeylMaximum (least)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 < t)
local notation "law" => linkMeasure n
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => ModeProduct.density β U 0
local notation "M" => WeylMaximum.density β U (fun _ => t)
local notation "I" => inverse β U
local notation "H" => fun (y : ℝ) (A : Config n) => inverse β A y

theorem monotone {u : ℝ} (h : u ≤ t) : I u ≤ I t := by
  by_cases y : s ≤ u
  · rw [inverse,inverse,if_pos y,if_pos (y.trans h)]
  rw [inverse,if_neg y]
  exact nonnegative _ _ _

theorem shrink : Tendsto (fun m : ℕ => t / 2^m) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,inv_pow,mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul t

theorem vanishes : ∀ᶠ m : ℕ in atTop, I (t/2^m) = 0 := by
  rcases (Real.sqrt_nonneg (least U)).eq_or_lt with e|e
  · exact Eventually.of_forall fun m => by simp [inverse,← e]
  filter_upwards [(shrink t).eventually (gt_mem_nhds e)] with m p using if_neg p.not_ge

include lo even ht in
theorem endpoint :
    Tendsto (fun m : ℕ => ∫ A, inverse β A (t/2^m) ∂law) atTop (𝓝 0) := by
  have y := integrable β lo even t
  have z : Tendsto (fun m : ℕ => ∫ A, inverse β A (t/2^m) ∂law)
      atTop (𝓝 (∫ _ : Config n, (0:ℝ) ∂law)) := by
    refine tendsto_integral_of_dominated_convergence (H t)
      (fun m => (measurable β _).aestronglyMeasurable) y
      (fun m => Eventually.of_forall fun A => ?_) (Eventually.of_forall fun A => ?_)
    · rw [Real.norm_of_nonneg (nonnegative _ _ _)]
      exact monotone β A t (div_le_self ht.le (one_le_pow₀ (by norm_num)))
    exact tendsto_const_nhds.congr' ((vanishes β A t).mono fun _ h => h.symm)
  simpa only [integral_zero] using z

end

/-! Compare the cumulative vacuum probabilities at two consecutive dyadic cutoffs with the reciprocal contribution between those cutoffs. -/
section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open WeylMaximum (least)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 < t)
local notation "law" => linkMeasure n
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => ModeProduct.density β U 0
local notation "M" => WeylMaximum.density β U (fun _ => t)
local notation "I" => inverse β U
local notation "H" => fun (y : ℝ) (A : Config n) => inverse β A y

def small := if s ≤ t then G / t else 0

theorem borel : Measurable (fun A : Config n => small β A t) := by
  have h := Real.continuous_sqrt.measurable.comp (WeylMaximum.measurable (n:=n))
  exact Measurable.ite (measurableSet_le h measurable_const)
    ((ModeProduct.borel β 0).div measurable_const) measurable_const

theorem supported :
    (∫ A, small β A t ∂law) =
    (∫ A in {A : Config n | Real.sqrt (least A) ≤ t},
      ModeProduct.density β A 0 ∂law) / t := by
  have h := Real.continuous_sqrt.measurable.comp (WeylMaximum.measurable (n:=n))
  have z : MeasurableSet {A : Config n | Real.sqrt (least A) ≤ t} :=
    measurableSet_le h measurable_const
  rw [← integral_div,← integral_indicator z]
  rfl

include ht

theorem positive_small : 0 ≤ small β U t := by
  unfold small
  split
  · exact div_nonneg (ModeProduct.nonnegative_density _ _ _) ht.le
  exact le_rfl

omit ht in
theorem first : small β U t ≤ I t := by
  unfold small inverse
  split
  · rename_i e
    rcases (Real.sqrt_nonneg (least U)).eq_or_lt with h|h
    · have y := (Real.sqrt_eq_zero (WeylMaximum.interval U).1).mp h.symm
      rw [WeylMaximum.singular β U y,zero_div,zero_div]
    exact div_le_div_of_nonneg_left (ModeProduct.nonnegative_density _ _ _) h e
  exact le_rfl

include lo even in
theorem finite : Integrable (fun A : Config n => small β A t) law := by
  refine (integrable β lo even t).mono' (borel β t).aestronglyMeasurable
    (Eventually.of_forall fun A => ?_)
  rw [Real.norm_of_nonneg (positive_small _ _ _ ht)]
  exact first β A t

theorem shell :
    I t - I (t/2) ≤ 2 * small β U t - small β U (t/2) ∧
    2 * small β U t - small β U (t/2) ≤ 2 * (I t - I (t/2)) := by
  by_cases h : s ≤ t/2
  · have e := h.trans (half_le_self ht.le)
    rw [inverse,inverse,small,small,if_pos h,if_pos e,if_pos h,if_pos e]
    constructor <;> apply le_of_eq <;> ring
  have g := lt_of_not_ge h
  have u := first β U t
  by_cases y : s ≤ t
  · rw [small,inverse,if_pos y,if_pos y] at u
    have v := div_le_div_of_nonneg_left (ModeProduct.nonnegative_density β U 0)
      (half_pos ht) g.le
    rw [inverse,inverse,small,small,if_neg h,if_pos y,if_neg h,if_pos y]
    rw [show G / (t/2) = 2*(G/t) by ring] at v
    constructor <;> linarith
  simp only [inverse,small,if_neg y,if_neg h,sub_zero,mul_zero,le_refl,and_self]

end

/-! A finite telescoping argument charges one boundary term and every dyadic lower level. All multiplicities and endpoint ties are kept. -/
section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open WeylMaximum (least)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 < t)
local notation "law" => linkMeasure n
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => ModeProduct.density β U 0
local notation "M" => WeylMaximum.density β U (fun _ => t)
local notation "I" => inverse β U
local notation "H" => fun (y : ℝ) (A : Config n) => inverse β A y
local notation "C" => small β U
local notation "D" => fun (y : ℝ) => ∫ A : Config n, small β A y ∂linkMeasure n
local notation "R" => fun (y : ℝ) => ∫ A : Config n, inverse β A y ∂linkMeasure n

variable (m : ℕ)

include ht in
theorem telescope :
    I t - I (t/2^m) ≤
      C t + (∑ i ∈ Finset.range m, C (t/2^i)) - C (t/2^m) ∧
    C t + (∑ i ∈ Finset.range m, C (t/2^i)) - C (t/2^m) ≤
      2 * (I t - I (t/2^m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := shell β U (t/2^m) (by positivity)
    rw [Finset.sum_range_succ,pow_succ,← div_div]
    constructor <;> linarith

include ht in
theorem sandwich :
    I t - I (t/2^m) ≤ C t + ∑ i ∈ Finset.range m, C (t/2^i) ∧
    C t + (∑ i ∈ Finset.range m, C (t/2^i)) ≤ 2 * I t := by
  have h := telescope β U t ht m
  have l := positive_small β U (t/2^m) (by positivity)
  have v := first β U (t/2^m)
  constructor <;> linarith

include lo even ht in
theorem integrated :
    R t - R (t/2^m) ≤ D t + (∑ i ∈ Finset.range m, D (t/2^i)) ∧
    D t + (∑ i ∈ Finset.range m, D (t/2^i)) ≤ 2 * R t := by
  have r := integrable β lo even t
  have g := integrable β lo even (t/2^m)
  have u := finite β lo even t ht
  have e (i : ℕ) (_ : i ∈ Finset.range m) :=
    finite β lo even (t/2^i) (by positivity)
  have v := u.add (integrable_finsetSum _ e)
  have l := integral_mono (r.sub g) v (fun A => (sandwich β A t ht m).1)
  have h := integral_mono v (r.const_mul 2) (fun A => (sandwich β A t ht m).2)
  simp only [Pi.add_apply,Pi.sub_apply] at l h
  rw [integral_sub r g,integral_add u (integrable_finsetSum _ e),
    integral_finsetSum _ e] at l
  rw [integral_add u (integrable_finsetSum _ e),integral_finsetSum _ e,
    integral_const_mul] at h
  exact ⟨l,h⟩

end

end
end XuGap.WeylTail
#print axioms XuGap.WeylTail.monotone
#print axioms XuGap.WeylTail.shrink
#print axioms XuGap.WeylTail.vanishes
#print axioms XuGap.WeylTail.endpoint
#print axioms XuGap.WeylTail.small
#print axioms XuGap.WeylTail.borel
#print axioms XuGap.WeylTail.supported
#print axioms XuGap.WeylTail.positive_small
#print axioms XuGap.WeylTail.first
#print axioms XuGap.WeylTail.finite
#print axioms XuGap.WeylTail.shell
#print axioms XuGap.WeylTail.telescope
#print axioms XuGap.WeylTail.sandwich
#print axioms XuGap.WeylTail.integrated
