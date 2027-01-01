import ChargeLimit.Bulk.Orientation
import ChargeLimit.ForceCollar

/-! Bound all cutoff factors, drop only nonnegative action terms and retain one distinct face per pivot. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

lemma discard (U : GaugeField (N*2)) (hs : 0 ≤ s) :
    (∏ p ∈ faces N, Gibbs.kernel s (Force.loop p U)) ≤
      ∏ e ∈ pivots (N*2), Gibbs.kernel s (square e U) := by
  refine (Finset.prod_le_prod_of_subset_of_le_one (face_sub N)
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ _ => Gibbs.kernel_le hs _)).trans_eq ?_
  rw [Finset.prod_image (face_inj N).injOn]
  simp only [Gibbs.kernel,orientation]

lemma atom_upper (K : Force.Collar c) (β : ℝ) (g : SU2) :
    atom β c g ≤ K.C * Gibbs.kernel (β/2) g := by
  rw [atom,Gibbs.kernel,← Force.energy_eq,mul_comm (Real.exp _)]
  have h : -(β/2) * (2 * Force.energy g) = -β * Force.energy g := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (K.value g) (Real.exp_pos _).le

lemma weight_upper (K : Force.Collar c) (hb : 0 < β) (U : GaugeField (N*2)) :
    wilsonWeight β c U ≤
      (fieldFactor N β * K.C^(faces N).card) *
        ∏ e ∈ pivots (N*2), Gibbs.kernel (β/2) (square e U) := by
  rw [product β K.valid,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (factor_pos _ _).le
  refine (Finset.prod_le_prod (fun _ _ => atom_nn K.valid _ _)
    (fun _ _ => atom_upper K β _)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (discard U (by positivity)) (pow_nonneg K.pos.le _)

end ChargeLimit.Bulk
