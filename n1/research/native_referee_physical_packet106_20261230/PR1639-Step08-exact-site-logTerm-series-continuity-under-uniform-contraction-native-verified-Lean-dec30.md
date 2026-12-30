Exact pinned Lean4.32 trust-zero warningsAsError exit0, one standard-three-axiom report. Defines exact expression of author's logTerm after A=1−κK, proves continuousOn with uniform geometric bound of diagonal matrix powers by continuousOn_tsum. Minimal imports, explicit hA.pow and coordinate continuity. Exact author Decay wrapper still separate (heavy import previous timed out); actual matrix contraction/entry bound supplied mathematically and by author's existing gap_decay. Exact source/log:
5960a863a428ddcee9f41bc718172022d5cb2bed33da7d62e3a9b358777545bd  t06-uv20/donor/Step08SiteLogContinuityKernel.lean
db6874da03c1f6c9f27b76a97c41cb09952c37e750c490d5f1f5140b0f1f89ae  t06-uv20/donor/Step08SiteLogContinuityKernel.olean
21c43bf2f4642be3d05273abba5d5e63416200e06e1616840db7ba1f6d57ff41  t06-uv20/donor/step08-site-log-continuity-kernel-replay.log
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic
namespace Paper
open Matrix Complex
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exact scalar-entry series defining the author's Decay.logTerm. This
minimal kernel needs only a uniform geometric power bound. -/
def contractionSiteLog (A : Matrix n n ℂ) (p : n) : ℂ :=
  -∑' k : ℕ, (A^(k+1)) p p/(k+1)

theorem contractionSiteLog_continuousOn
    (A : ℝ → Matrix n n ℂ) (p : n) (S : Set ℝ) (θ : ℝ)
    (hA : ContinuousOn A S) (hθ0 : 0 ≤ θ) (hθ1 : θ<1)
    (hb : ∀ t∈S, ∀ k : ℕ, ‖(A t^(k+1)) p p‖≤θ^(k+1)) :
    ContinuousOn (fun t => contractionSiteLog (A t) p) S := by
  unfold contractionSiteLog
  apply ContinuousOn.neg
  apply continuousOn_tsum (u:=fun k : ℕ => θ^(k+1))
  · intro k
    have hp : ContinuousOn (fun t => A t^(k+1)) S := hA.pow _
    exact ((continuous_id.matrix_elem p p).comp_continuousOn hp).div_const _
  · have hs := (summable_geometric_of_lt_one hθ0 hθ1).mul_left θ
    exact hs.congr (fun k => by rw [pow_succ,mul_comm])
  · intro k t ht
    rw [norm_div]
    have hn : (1:ℝ) ≤ ‖(k:ℂ)+1‖ := by
      rw [show (k:ℂ)+1=((k+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 k
    exact (div_le_self (norm_nonneg _) hn).trans (hb t ht k)

#print axioms contractionSiteLog_continuousOn
end
end Paper
'Paper.contractionSiteLog_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
