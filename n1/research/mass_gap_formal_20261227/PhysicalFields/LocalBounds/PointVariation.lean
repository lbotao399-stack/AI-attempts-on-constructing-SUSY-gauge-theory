import LocalBounds.CutAlgebra
import LocalBounds.RayAlgebra
import LocalBounds.TestColumns
import LocalBounds.OperatorTest

/-!
A point-field variation is first a relation on unsmeared sesquilinear
forms on the original energy domain. Compression and Fourier testing
will produce the bounded commutators in both columns.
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
variable {z : Z}

def Compose.formVariation (A B : Point s) (Q W : Module.End ℂ D) : Prop :=
  ∀ x y, B.form x y = A.form (W x) y - A.form x (Q y)

theorem Compose.form_bracket (he : 0 < e) {A B : Point s}
    {Q W : Module.End ℂ D} (h : formVariation A B Q W) (R : Op H)
    (q : ∀ x, s.cut.core he.le (R x) = Q (s.cut.core he.le x))
    (w : ∀ x, s.cut.core he.le (ContinuousLinearMap.adjoint R x) =
      W (s.cut.core he.le x)) :
    B.block e = R * A.block e - A.block e * R := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [B.matrix he,h,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,
    A.matrix he,A.matrix he,q,w]

theorem Compose.point_brackets (S : Superalgebra D)
    (r : EnergyCut (S.P 0) s.P) (he : 0 < e) {A B C : Point s}
    (hb : formVariation A B (S.Q 0) (S.bar 0)) (hc : formVariation A C (S.bar 0) (S.Q 0)) :
    B.block e = S.cutQ r he.le 0 * A.block e - A.block e * S.cutQ r he.le 0 ∧
    C.block e = S.cutBar r he.le 0 * A.block e - A.block e * S.cutBar r he.le 0 := by
  have q (x : H) : s.cut.core he.le (S.cutQ r he.le 0 x) = S.Q 0 (s.cut.core he.le x) :=
    Subtype.ext (S.preserve r he.le (r.core_fixed he.le x) 0).1
  have w (x : H) : s.cut.core he.le (S.cutBar r he.le 0 x) = S.bar 0 (s.cut.core he.le x) :=
    Subtype.ext (S.preserve r he.le (r.core_fixed he.le x) 0).2
  refine ⟨form_bracket he hb _ q ?_,form_bracket he hc _ w ?_⟩
  · rw [S.cut_adjoint]
    exact w
  · rw [← S.cut_adjoint r he.le 0,ContinuousLinearMap.adjoint_adjoint]
    exact q

theorem Compose.star_commute {A B : Op H} (h : Commute A B) : Commute (star A) (star B) := by
  have k := congrArg star h.symm.eq
  rw [star_mul,star_mul] at k
  exact k

theorem Compose.charge_motion (q : Charges g φ) (he : 0 < e) (i : Fin 2) (x : Spacetime) :
    Commute ((m.tr e).L x) (q.physical.cutQ q.cut he.le i) ∧
    Commute ((m.tr e).R x) (q.physical.cutQ q.cut he.le i) := by
  obtain ⟨hl,hr⟩ := bar_motion q he i x
  have hs : star (q.physical.cutBar q.cut he.le i) = q.physical.cutQ q.cut he.le i := by
    have h : star (q.physical.cutQ q.cut he.le i) = q.physical.cutBar q.cut he.le i :=
      q.physical.cut_adjoint q.cut he.le i
    rw [← h,star_star]
  have l := star_commute hr
  have r := star_commute hl
  rw [← tr_left_star g he,star_star,hs] at l
  rw [tr_left_star g he,hs] at r
  exact ⟨l,r⟩

#print axioms XuGap.Compose.form_bracket
#print axioms XuGap.Compose.point_brackets
#print axioms XuGap.Compose.star_commute
#print axioms XuGap.Compose.charge_motion
end XuGap
