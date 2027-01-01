import ChargeLimit.JointLaw.Linear

/-! No affine combination of the six color vectors can concentrate around a constant on a smaller scale. -/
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
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}
variable {w : Face → ℝ}

lemma one_coefficient (H : Expense c) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hR : 0 ≤ R) (hl : Real.log β ≤ R * count N)
    (w : Face → ℝ) (v : Fin 3 → ℝ) (y : Paper.Lattice (N*2)) (p : Face) :
    floor H R * w p ^ 2 ≤ β * mean β c (observe (residual w v) y) := by
  by_cases hw : w p = 0
  · rw [hw,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (zero_le_one.trans (H.large.trans hb))
      (Plaquettes.nonneg _ hc (fun _ => residual_nn _ _ _))
  have he : observe (residual w v) y =
      fun U => w p ^ 2 * observe (linear p w v).error y U :=
    funext fun _ => (linear_sq hw v _).symm
  rw [he,Plaquettes.const_mul,mul_left_comm,mul_comm (floor _ _)]
  exact mul_le_mul_of_nonneg_left (prediction H hn hb hR hl _ y) (sq_nonneg _)

theorem coercive (H : Expense c) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hR : 0 ≤ R) (hl : Real.log β ≤ R * count N)
    (w : Face → ℝ) (v : Fin 3 → ℝ) (y : Paper.Lattice (N*2)) :
    floor H R / 6 * (∑ p, w p ^ 2) ≤ β * mean β c (observe (residual w v) y) := by
  have he := Finset.sum_le_sum (s:=Finset.univ)
    (fun p _ => one_coefficient H hc hn hb hR hl w v y p)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Haar.six,nsmul_eq_mul] at he
  push_cast at he
  linarith only [he]

end ChargeLimit.JointLaw
