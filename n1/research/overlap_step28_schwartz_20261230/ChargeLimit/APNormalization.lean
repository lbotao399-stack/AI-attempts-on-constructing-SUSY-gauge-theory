import ChargeLimit.APFlux
import ChargeLimit.APCost
import ChargeLimit.APReal

/-! Literal two-phase Wilson normalization and the bare logarithmic response. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}

def wilsonCost (N : ℕ+) := (N.val:ℝ)^4 * latticeSq (mesh N) / 8

lemma cost_pos (n : 1 < N.val) : 0 < wilsonCost N := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have ht := lattice_pos n
  unfold wilsonCost
  positivity

theorem cost (cut : Lattice N) (he : i ≠ j) :
    Tree.kinetic (probe i (cosSite cut j)) / 16 + Tree.kinetic (probe i (sinSite cut j)) / 16 =
      wilsonCost N := by
  have hh : Whitney.mass (Whitney.diff j (cosSite cut j)) +
      Whitney.mass (Whitney.diff j (sinSite cut j)) = (N.val:ℝ)^4 * latticeSq (mesh N) := by
    rw [Whitney.mass,Whitney.mass,← Finset.sum_add_distrib]
    simp only [diff_cost,Finset.sum_const,Finset.card_univ,TreeHaar.card_sites,nsmul_eq_mul,
      Nat.cast_pow]
  change Tree.kinetic (probe i (shape cut j false)) / 16 +
    Tree.kinetic (probe i (shape cut j true)) / 16 = _
  rw [kinetic cut false he,kinetic cut true he,wilsonCost,← hh]
  simp only [shape,Bool.false_eq_true,if_false,if_true]
  ring

theorem wilson_limit (cut : Lattice N) (he : i ≠ j) :
    Tendsto (fun t => (bare (Tree.lift (probe i (cosSite cut j)) t) +
      bare (Tree.lift (probe i (sinSite cut j)) t)) / t^2) (𝓝[≠] 0)
      (𝓝 (wilsonCost N)) := by
  rw [← cost cut he]
  simp only [add_div]
  exact (bare_cost _).add (bare_cost _)

def screening (cut : Lattice N) (i j : Fin 4) := -vacuum cut i j / wilsonCost N

lemma screening_eq (n : 1 < N.val) (cut : Lattice N) (i j : Fin 4) :
    screening cut i j = -(∑ p : Lattice N, value i j (momentum p) (mesh N)) / wilsonCost N := by
  rw [screening,discrete n]

end ChargeLimit.Screening
