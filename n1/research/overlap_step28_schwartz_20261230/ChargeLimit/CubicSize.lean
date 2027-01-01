import ChargeLimit.CubicExpansion

/-! Both trial fields must be bounded in total coordinate mass with no period factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

namespace Modulus
variable {L : Bounds c} (P : Modulus L) {A : Tree.Links N}

open Coordinates (seed_mass seed_fiber)

lemma kinetic_pos (D : Tree.Links N) : 0 ≤ Tree.kinetic D :=
  Finset.sum_nonneg fun _ _ => Whitney.positive _

lemma diff (X Y : Field N) : sq Y ≤ 2*sq (X-Y) + 2*sq X := by
  unfold sq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  linarith only [sq_nonneg (2*X i - Y i)]

def budget (L : Bounds c) := 1024*L.C + 4

lemma budget_pos : 0 < budget L := by unfold budget; linarith [L.C_pos]

lemma opt_bound (L : Bounds c) (A : Tree.Links N) :
    sq (encode (Forest.optimum N A)) ≤ budget L * Forest.mass A := by
  have he := L.variational L.zero_le L.origin (seed_fiber A)
  rw [L.identify] at he
  have hk : 0 ≤ diag (action c 0) 0 (encode (Forest.optimum N A)) := by
    rw [flat L.valid]
    exact div_nonneg (kinetic_pos _) (by norm_num)
  have hu : diag (action c 0) 0 (seed N A) ≤ L.C * sq (seed N A) := by
    unfold diag
    linarith only [L.upper L.zero_le L.origin (seed N A) (seed N A),
      le_abs_self (hessian (action c 0) 0 (seed N A) (seed N A))]
  rw [← seed_mass,budget]
  have hv := mul_nonneg L.C_pos.le (nonneg (seed N A))
  linarith only [diff (seed N A) (encode (Forest.optimum N A)),he,hk,hu,hv,nonneg (seed N A)]

end Modulus

end Bounds

end ChargeLimit.Chart
