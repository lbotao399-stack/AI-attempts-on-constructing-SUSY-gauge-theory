import LocalBounds.TestVariations
import LocalBounds.WordLimit

/-!
A compressed supercharge commutator of an actual whole word is
the commutator of its two outer cuts. No projection between the
factors of the word is introduced.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z} {W : ℕ → Ops D} {M : ℝ} {N : ℕ}


def Compose.wordBracket (Q : Ops D) (W : ℕ → Ops D) (i : ℕ) := Q * W i - W i * Q

theorem Compose.word_bracket (he : 0 < e) (A Q : Ops D) (R : Op H)
    (q : ∀ x, s.cut.core he.le (R x) = Q.act (s.cut.core he.le x))
    (w : ∀ x, s.cut.core he.le (star R x) = Q.dagger.act (s.cut.core he.le x)) :
    cutAt s e (Q*A-A*Q) = R * cutAt s e A - cutAt s e A * R := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [word_matrix s he,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,
    word_matrix s he,word_matrix s he,q,← ContinuousLinearMap.star_eq_adjoint,w]
  change ⟪_,Q.act (A.act _)-A.act (Q.act _)⟫_ℂ = _
  have h := Q.dagger.pair
  rw [Continuum.Ops.involution] at h
  rw [inner_sub_right,h]

def Compose.rayOp (q : Charges g φ) (z : Z) : Ops D :=
  ⟨undottedCharge q.physical z,spinCharge q.physical z,charge_pair q.physical z⟩

theorem Compose.ray_dagger (q : Charges g φ) (z : Z) :
    (rayOp q z).dagger.act = spinCharge q.physical z :=
  (rayOp q z).pair.unique (charge_pair q.physical z)

theorem Compose.ray_brackets (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 < e) (A : Ops D) :
    let S := rayAlgebra q.physical hz
    let Q := rayOp q z
    cutAt s e (Q*A-A*Q) = S.cutQ q.cut he.le 0 * cutAt s e A - cutAt s e A * S.cutQ q.cut he.le 0 ∧
    cutAt s e (Q.dagger*A-A*Q.dagger) =
      S.cutBar q.cut he.le 0 * cutAt s e A - cutAt s e A * S.cutBar q.cut he.le 0 := by
  let S := rayAlgebra q.physical hz
  have a (x : H) : s.cut.core he.le (S.cutQ q.cut he.le 0 x) =
      (rayOp q z).act (s.cut.core he.le x) :=
    Subtype.ext (S.preserve q.cut he.le (q.cut.core_fixed he.le x) 0).1
  have b (x : H) : s.cut.core he.le (S.cutBar q.cut he.le 0 x) =
      (rayOp q z).dagger.act (s.cut.core he.le x) := by
    rw [ray_dagger]
    exact Subtype.ext (S.preserve q.cut he.le (q.cut.core_fixed he.le x) 0).2
  have adj : star (S.cutQ q.cut he.le 0) = S.cutBar q.cut he.le 0 :=
    S.cut_adjoint q.cut he.le 0
  refine ⟨word_bracket he A _ _ a ?_,word_bracket he A _ _ b ?_⟩
  · rw [adj]
    exact b
  · rw [← adj,star_star,Continuum.Ops.involution]
    exact a

#print axioms XuGap.Compose.word_bracket
#print axioms XuGap.Compose.ray_dagger
#print axioms XuGap.Compose.ray_brackets
end XuGap
