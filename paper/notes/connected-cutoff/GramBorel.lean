import GramJetPiece
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Interpolate an arbitrary real jet at zero. At each derivative order only
finitely many summands need a bound from compact support. -/
namespace Paper.ConnectedCutoff
open Filter
open scoped ContDiff Topology

theorem gram_borel (a : ℕ → ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ m, iteratedDeriv m g 0 = a m := by
  choose f hf hj hb hc using fun n : ℕ =>
    gram_jet_piece (a n) n ((1/2:ℝ)^n) (by positivity)
  choose C hC using fun k n => gram_jet_bound (hf n) (hc n) k
  let v : ℕ → ℕ → ℝ := fun k n => if k < n then (1/2:ℝ)^n else C k n
  have hv (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (v k) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).congr_atTop
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (if_pos hn).symm
  have hbound (k n : ℕ) (x : ℝ) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold v
    split_ifs with h
    · exact hb n k h x
    · exact hC k n x
  refine ⟨fun x => ∑' n, f n x,contDiff_tsum (N := ⊤) hf hv hbound,fun m => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_tsum_apply (N := ⊤) hf hv hbound (k := m) le_top 0,
    tsum_eq_single m,← iteratedDeriv_eq_iteratedFDeriv,hj,if_pos rfl]
  intro n hn
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,hj,if_neg hn.symm,norm_zero]

end Paper.ConnectedCutoff
