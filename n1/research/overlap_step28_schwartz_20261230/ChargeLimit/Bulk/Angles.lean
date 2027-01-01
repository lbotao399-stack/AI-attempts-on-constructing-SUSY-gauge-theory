import ChargeLimit.Bulk.Marginal

/-! Transpose the two real coordinate layouts without enlarging the maximum norm. Dilation is the physical angular path. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

def angles (X : Space (Edge N)) : Tree.Links N :=
  fun a i x => X (x,i) a

lemma angles_norm (X : Space (Edge N)) : ‖angles X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
  exact (norm_le_pi_norm (X (x,i)) a).trans (norm_le_pi_norm X _)

lemma scale_angles (X : Space (Edge N)) (s : ℝ) :
    put (s • X) = Tree.lift (angles X) s := by
  rw [← Gibbs.ray]
  rfl

structure Scale where
  a : ℝ
  pos : 0 < a
  small : a ≤ 1
  chord_le : ∀ {r : ℝ}, r ≤ 1 → ∀ v : Tree.Vec, ‖v‖ ≤ a*r → chord (Chart.link v) ≤ r

lemma scaling : Nonempty Scale := by
  obtain ⟨K,hk,h⟩ := Chart.Coordinates.bounded 1
  refine ⟨⟨min 1 K⁻¹,lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩⟩
  intro r hr v hv
  have hp : 0 ≤ r := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv)
    (lt_min zero_lt_one (by positivity))
  have hs := hv.trans (mul_le_of_le_one_left hp (min_le_left _ _))
  have hh := h v 0 (hs.trans hr) (by simp)
  rw [Chart.link_zero,sub_zero] at hh
  refine hh.trans ((le_inv_mul_iff₀ hk).mp ?_)
  exact hv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp)

lemma Scale.segment (D : Scale) {X : Space (Edge N)} (hr : r ≤ 1) (hx : ‖X‖ ≤ D.a*r)
    (hs : |s| ≤ 1) (e : Edge N) : chord (put (s • X) e) ≤ r := by
  refine D.chord_le hr _ ((norm_le_pi_norm (s • X) e).trans ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hx

end ChargeLimit.Bulk
