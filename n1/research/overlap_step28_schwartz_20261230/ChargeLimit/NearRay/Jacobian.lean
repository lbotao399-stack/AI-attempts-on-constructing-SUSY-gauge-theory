import ChargeLimit.NearRay.GridLaw
import ChargeLimit.Bulk.Dilation

/-! Contraction increases the product of cosines in the angular density. Only the explicit Euclidean dilation cost remains. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
open Bulk (count)
open Fluctuation (pf)
open FlatDet (reference)
variable {N : ℕ+} {E : Type} [Fintype E] {t r J a b C : ℝ}
  {u : Space E} {W : LocalHaar.Window} {D n j : ℕ} {H : Disk}
  {f g : GaugeField N → ℝ}

lemma cosine (ht : |t| ≤ 1) (ha : |a| ≤ 1) :
    |Real.cos a| ≤ |Real.cos (t*a)| := by
  have hl := abs_le.mp ha
  have hp := Real.pi_gt_three
  have hu := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t*a))
    (ha.trans (by linarith : (1:ℝ) ≤ Real.pi))
    ((abs_mul t a).le.trans (mul_le_of_le_one_left (abs_nonneg _) ht))
  rw [Real.cos_abs,Real.cos_abs] at hu
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
    (show a ∈ Icc _ _ from ⟨by linarith,by linarith⟩))]
  exact hu.trans (le_abs_self _)

lemma jacobian (ht : |t| ≤ 1) (hu : ‖u‖ ≤ 1) : cosines u ≤ cosines (t • u) := by
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun e _ => cosine ht ?_
  exact (Real.norm_eq_abs _).ge.trans
    ((norm_le_pi_norm (u e) _).trans ((norm_le_pi_norm u e).trans hu))

lemma positive (u : Space E) : 0 ≤ cosines u := Finset.prod_nonneg fun _ _ => abs_nonneg _

lemma inverse (hd : 0 < D) (hj : j < n) : (turn D n j)⁻¹ ≤ 1+1/(D:ℝ) := by
  have hp := half hd hj
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < turn D n j)]
  have he := mul_le_mul_of_nonneg_left (bounds hd hj).1 (by positivity : 0 ≤ 1+1/(D:ℝ))
  exact le_trans (le_of_eq (by field_simp; ring)) he

end ChargeLimit.NearRay
