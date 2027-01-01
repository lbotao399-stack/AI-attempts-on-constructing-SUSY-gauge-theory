import ChargeLimit.SealSetup
import ChargeLimit.GasProduct

/-! Polynomial scales used only outside the inner plateau. -/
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
variable {B D : ℝ}

def bulk (N : ℕ+) := 270 * (N.val:ℝ)^4
def size (M β : ℝ) (N : ℕ+) := 4 * β * (bulk N * M)

lemma bulk_faces (N : ℕ+) : ((faces N).card:ℝ) ≤ bulk N := by
  refine (FreeHessian.face_count N).trans_eq ?_
  rw [Gibbs.m,TreeHaar.card_free,bulk]
  push_cast
  ring

lemma bulk_free (N : ℕ+) : (Fintype.card (TreeHaar.Free N):ℝ) ≤ bulk N := by
  rw [TreeHaar.card_free,bulk]
  push_cast
  gcongr
  norm_num

lemma bulk_one (N : ℕ+) : 1 ≤ bulk N := by
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn)

lemma size_one (hm : 1 ≤ M) (hb : 1 ≤ β) (N : ℕ+) : 1 ≤ size M β N :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hb)
    (one_le_mul_of_one_le_of_one_le (bulk_one N) hm)

lemma size_bound (hm : 1 ≤ M) (hb : 1 ≤ β) (N : ℕ+) :
    1 + β*(bulk N * M) + bulk N * M + bulk N * M ≤ size M β N := by
  have he := one_le_mul_of_one_le_of_one_le (bulk_one N) hm
  have ht := le_mul_of_one_le_left (zero_le_one.trans he) hb
  unfold size
  linarith only [he,ht]

end ChargeLimit.BoxLaw
