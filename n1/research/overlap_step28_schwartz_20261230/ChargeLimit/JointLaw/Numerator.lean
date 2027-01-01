import ChargeLimit.JointLaw.Average

/-! Compare the exponential moment in the original massless law with a scalar Haar budget. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

open Plaquettes (pre pre_pos numerator)

lemma increase (σ : Equiv.Perm (Fin 4)) (hs : 0 ≤ s) (hi : i ≠ 0) (ht : 0 ≤ τ)
    (hw : ∀ X, 0 ≤ W X) (U : GaugeField (N*2)) :
    (∏ e ∈ pivots (N*2), Gibbs.kernel s (square e U)) * trial σ W U ≤ product s σ i τ W U := by
  have he := extra_nn (N:=N) σ i ht hw
  refine (mul_le_mul_of_nonneg_left (trial_le σ hi ht hw U)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun e _ => mul_nonneg (Real.exp_pos _).le
    (add_nonneg zero_le_one (he e U))) fun e _ => ?_
  rw [mul_add,mul_one,factor]
  exact add_le_add le_rfl (mul_le_of_le_one_left (he e U) (Gibbs.kernel_le hs _))

lemma compare (K : Force.Collar c) (hb : 0 < β) (σ : Equiv.Perm (Fin 4))
    (hi : i ≠ 0) (ht : 0 ≤ τ) (hn : ∀ X, 0 ≤ W X)
    (a : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    Real.exp (aggregate σ W a U) * Contact.density β c U ≤
      pre K N β * product (β/2) σ i τ W (reframe σ a U) := by
  rw [aggregate_exp σ hn,mul_comm]
  refine (mul_le_mul_of_nonneg_right (rotated K hb σ a U) (trial_nn _ hn _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (increase σ (by positivity) hi ht hn _) (pre_pos _ _ _).le

lemma Aligned.mean_exp (h : Aligned σ i p) (K : Force.Collar c) (hb : 0 < β)
    (ht : 0 ≤ τ) (hw : Continuous W) (hn : ∀ X, 0 ≤ W X) (hm : ∀ X, average p W X = τ)
    (a : Paper.Lattice (N*2)) :
    mean β c (fun U => Real.exp (aggregate σ W a U)) ≤
      numerator K N β (fun _ => τ) / Minor.fermionic N β c := by
  have hh := product_cont (β/2) σ i τ hw N
  have hp := JointLaw.law σ a
  have hi : Continuous (fun U => pre K N β * product (β/2) σ i τ W (reframe σ a U)) :=
    continuous_const.mul (hh.comp (reframe_cont _ _))
  have he : (∫ U, product (β/2) σ i τ W (reframe σ a U) ∂gaugeMeasure (N*2)) =
      ∫ U, product (β/2) σ i τ W U ∂gaugeMeasure (N*2) := by
    conv_rhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hh.aestronglyMeasurable]
  refine div_le_div_of_nonneg_right ?_ (Minor.comparison _ _ K.valid).1.le
  refine (integral_mono (Plaquettes.integrable β K.valid (aggregate_cont σ hw hn a).rexp)
    (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (compare K hb σ h.ne ht hn a)).trans_eq ?_
  rw [integral_const_mul,he,h.law _ hw hm,numerator,integral_const,probReal_univ,one_smul]

end ChargeLimit.JointLaw
