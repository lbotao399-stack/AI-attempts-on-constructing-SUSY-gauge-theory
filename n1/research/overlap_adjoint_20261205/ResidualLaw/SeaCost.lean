import ResidualLaw.SeaMarked

/-! Nonnegative first moments on the original normalized positive
law. Products below never use independence between gauge tests. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n
variable {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

structure SeaCost (t : ℝ) (f : r.gaugeConfig → ℝ) (B : ℝ) : Prop where
  nn : ∀ U, 0 ≤ f U
  finite : Integrable (fun U => sea_weight r t U * f U) μ
  le : (∫ U, sea_weight r t U * f U ∂μ) ≤ B

variable {r} {f g : r.gaugeConfig → ℝ} {A B c : ℝ}

theorem SeaCost.relax (u : SeaCost r m f A) (e : A ≤ B) : SeaCost r m f B :=
  ⟨u.nn,u.finite,u.le.trans e⟩

theorem SeaCost.add (u : SeaCost r m f A) (v : SeaCost r m g B) :
    SeaCost r m (fun U => f U + g U) (A+B) := by
  refine ⟨fun U => add_nonneg (u.nn U) (v.nn U),?_,?_⟩
  · simp only [mul_add]
    exact u.finite.add v.finite
  · simp only [mul_add]
    rw [integral_add u.finite v.finite]
    exact add_le_add u.le v.le

theorem SeaCost.scale (u : SeaCost r m f A) (hc : 0 ≤ c) :
    SeaCost r m (fun U => c * f U) (c*A) := by
  refine ⟨fun U => mul_nonneg hc (u.nn U),?_,?_⟩
  · simp_rw [mul_left_comm (sea_weight r m _) c]
    exact u.finite.const_mul c
  · simp_rw [mul_left_comm (sea_weight r m _) c]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left u.le hc

include hm hm1 in
theorem SeaCost.dom (u : SeaCost r m f A) (ng : ∀ U, 0 ≤ g U)
    (mg : Measurable g)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → g U ≤ f U) : SeaCost r m g A := by
  have e : ∀ U, sea_weight r m U * g U ≤ sea_weight r m U * f U := by
    intro U
    by_cases he : gaugeDensity r.beta U = 0
    · simp [sea_weight_zero r m U he]
    exact mul_le_mul_of_nonneg_left (h U he) (sea_weight_nonnegative r hm hm1 _)
  have t : Integrable (fun U => sea_weight r m U * g U) μ := by
    refine u.finite.mono' ((sea_weight_borel r m).mul mg).aestronglyMeasurable (ae_of_all _ ?_)
    intro U
    rw [Real.norm_of_nonneg (mul_nonneg (sea_weight_nonnegative r hm hm1 _) (ng U))]
    exact e U
  exact ⟨ng,t,(integral_mono t u.finite e).trans u.le⟩

variable (r)

include hm hm1 in
theorem sea_cost_const (h : 0 ≤ A) : SeaCost r m (fun _ => A) A := by
  refine ⟨fun _ => h,(sea_weight_integrable r m).mul_const _,?_⟩
  rw [integral_mul_const,sea_probability r hm hm1,one_mul]

theorem sea_cost_sum {ι : Type} (s : Finset ι) (f : ι → r.gaugeConfig → ℝ)
    (B : ι → ℝ) (h : ∀ i ∈ s, SeaCost r m (f i) (B i)) :
    SeaCost r m (fun U => ∑ i ∈ s, f i U) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨fun _ => le_rfl,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

#print axioms XuGap.SeaCost
#print axioms XuGap.SeaCost.relax
#print axioms XuGap.SeaCost.add
#print axioms XuGap.SeaCost.scale
#print axioms XuGap.SeaCost.dom
#print axioms XuGap.sea_cost_const
#print axioms XuGap.sea_cost_sum
end XuGap
