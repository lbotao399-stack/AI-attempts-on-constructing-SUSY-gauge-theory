import ChargeLimit.HarvestAbsorb
import ChargeLimit.FringeComparison

/-! Any prescribed algebraic accuracy in every matrix element at a sufficiently large logarithmic coupling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
variable {k n : ℕ}

def loss (M K : ℝ) := 36 * (1080*M)^2 * K^2 * 270

lemma loss_eq (M K β a : ℝ) (N : ℕ+) (k : ℕ) :
    36 * size M β N ^ 2 * K^2 * risk N β a * (N.val:ℝ)^k =
      loss M K * β^2 * (N.val:ℝ)^(12+k) * Real.exp (-(a^2/2048)*β) := by
  unfold size bulk risk loss
  rw [pow_add]
  ring

theorem Setup.entries (T : Setup c) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ risk N β T.a ≤ 1/2 ∧
      ∀ d e : Coarse N, |entry β c d e - reference T.r β d e| * (N.val:ℝ)^k ≤ 1 := by
  obtain ⟨M,m⟩ := T.profile.tiles
  obtain ⟨q,K,g⟩ := LocalResponse.exists_core
  obtain ⟨D,hD,hd⟩ := risk_band T.pos
  have ha := T.pos
  obtain ⟨C,hC,h⟩ := absorb (loss M K) 2 (12+k) (show 0 < T.a^2/2048 by positivity)
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  intro N β hb
  obtain ⟨hβ,hs⟩ := hd (hb.mono (le_max_left _ _))
  refine ⟨hβ,hs,?_⟩
  intro d e
  apply le_trans (mul_le_mul_of_nonneg_right (T.entry_bound m g hβ hs d e) (by positivity))
  rw [loss_eq]
  exact (h (hb.mono (le_max_right _ _))).2

end ChargeLimit.BoxLaw
