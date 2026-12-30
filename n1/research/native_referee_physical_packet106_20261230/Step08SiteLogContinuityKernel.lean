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
