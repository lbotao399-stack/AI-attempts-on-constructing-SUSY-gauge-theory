import ChargeLimit.Periodic.Finite

/-! Absorb the Wilson normalization error uniformly over all periods, using the proved logarithmic laws including their finite parts. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}

lemma growth {P : ℕ+ → ℝ} {B C : ℝ}
    (h : Tendsto (fun n : ℕ => P n.succPNat - B * Real.log (n.succPNat.val))
      atTop (𝓝 C)) : ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ+, |P N| ≤ M * N.val := by
  obtain ⟨M,hM⟩ := h.abs.bddAbove_range
  refine ⟨(|M| + 1) + |B|,by positivity,fun N => ?_⟩
  have ht : |P N.natPred.succPNat - B * Real.log N.natPred.succPNat.val| ≤ M :=
    hM (mem_range_self N.natPred)
  rw [PNat.succPNat_natPred] at ht
  have hn := period_ge N
  have hp : M ≤ (|M|+1) * N.val := by
    exact ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)).trans
      (le_mul_of_one_le_right (by positivity) hn)
  rw [add_mul]
  have hr := abs_sub_le (P N) (B * Real.log N.val) 0
  rw [sub_zero,sub_zero] at hr
  refine hr.trans ?_
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg hn)]
  exact add_le_add (ht.trans hp) (mul_le_mul_of_nonneg_left
    (Real.log_le_self (zero_le_one.trans hn)) (abs_nonneg _))

lemma pair_growth (e : i ≠ j) (hm : 0 < m) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ+,
      |Holonomy.gauge N i j m| ≤ M * N.val ∧ |Holonomy.combined N i j m| ≤ M * N.val := by
  have hn : Tendsto (fun n : ℕ => n.succPNat.val) atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨A,ha,hg⟩ := growth (P:=fun N => Holonomy.gauge N i j m)
    (Holonomy.gauge_limit (P:=Nat.succPNat) e hm hn)
  obtain ⟨D,_,hj⟩ := growth (P:=fun N => Holonomy.combined N i j m)
    (Holonomy.combined_limit (P:=Nat.succPNat) e hm hn)
  refine ⟨max A D,lt_max_of_lt_left ha,fun N =>
    ⟨(hg N).trans ?_,(hj N).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left A D) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_right A D) (by positivity)

end ChargeLimit.VectorLoop.WindowBound
