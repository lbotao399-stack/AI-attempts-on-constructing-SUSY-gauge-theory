import ChargeLimit.Bulk.Strong

/-! A common order-independent budget for arbitrary mixing matrices. No rate assumption on the prescribed scaling path. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}

def ceiling (Z : MatrixZ) := 1 + ∑ m, Minor.budget Z m
def growth (Z : MatrixZ) := Real.log (ceiling Z)

lemma ceiling_one (Z : MatrixZ) : 1 ≤ ceiling Z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => Minor.budget_nonneg Z m)

lemma growth_nn (Z : MatrixZ) : 0 ≤ growth Z := Real.log_nonneg (ceiling_one Z)

lemma total_le (Z : MatrixZ) (l : Fin k → Paper.Field) :
    Minor.total Z l ≤ Real.exp (k * growth Z) := by
  rw [Real.exp_nat_mul,growth,Real.exp_log (zero_lt_one.trans_le (ceiling_one Z)),
    Minor.total]
  conv_rhs => rw [← Fintype.card_fin k,← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => Minor.budget_nonneg _ _) fun i _ => ?_
  exact (Finset.single_le_sum (f:=Minor.budget Z) (fun m _ => Minor.budget_nonneg Z m)
    (Finset.mem_univ (l i))).trans (le_add_of_nonneg_left zero_le_one)

def volumeStep (L : Regulators) (n : ℕ) := (count (L.N n) : ℝ)
def adaptive (L : Regulators) (n : ℕ) :=
  volumeStep L n + (L.N n : ℝ) * growth (L.Z n)

lemma increases (hl : L.Scaling) : Tendsto (volumeStep L) atTop atTop := by
  have ht := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp (Pressure.periods hl)
  unfold volumeStep
  simpa only [Function.comp_def,count,Nat.cast_pow] using ht

end ChargeLimit.Bulk
