import MassBridge.CommonScale

/-! At fixed physical period the one-loop law makes the bare inverse coupling smaller than every inverse power of the spacing. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}

theorem beta_small (tr : Trajectory) (i : ℕ) {ε : ℝ} (e : 0 < ε) :
    Tendsto (fun N => tr.a N ^ ε * tr.β i N) atTop (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero e).comp (tendsto_nhdsWithin_iff.mpr
    ⟨tr.a_lim,Eventually.of_forall fun N => tr.a_pos N⟩)
  have t := h.neg.mul (tr.β_run i)
  rw [neg_zero,zero_mul] at t
  apply t.congr'
  filter_upwards [tr.a_lim.eventually (gt_mem_nhds zero_lt_one)] with N a
  have q := (Real.log_neg (tr.a_pos N) a).ne
  simp only [comp_apply, one_div,Real.log_inv]
  field_simp
  ring

theorem sqrt_small (tr : Trajectory) (i K : ℕ) :
    Tendsto (fun N => Real.sqrt (tr.a N) * tr.β i N ^ K) atTop (𝓝 0) := by
  by_cases e : K = 0
  · subst K
    simpa using tr.a_lim.sqrt
  have g : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  have h := (beta_small tr i (show 0 < 1/2/(K:ℝ) by positivity)).pow K
  rw [zero_pow e] at h
  apply h.congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [mul_pow,← Real.rpow_mul_natCast (tr.a_pos N).le,div_mul_cancel₀ _ g.ne',
    Real.sqrt_eq_rpow]

#print axioms MassBridge.beta_small
#print axioms MassBridge.sqrt_small

end MassBridge
end
