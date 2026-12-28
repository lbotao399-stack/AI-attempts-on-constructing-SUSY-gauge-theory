import RayCommutator
import LocalBounds.FrameSite
import XuGap.BandActions

/-!
# Dotted and undotted variations on a single field

This includes the anticommutator. In the first descent the
dotted charge uses the companion spinor, while the derivative
still points along the original null ray.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


theorem cut_rotated (he : 0 < e) (A Q : Ops D) (R : OpH)
    (q : ∀ x, s.cut.core he.le (R x) = Q.act (s.cut.core he.le x))
    (w : ∀ x, s.cut.core he.le (star R x) = Q.dagger.act (s.cut.core he.le x))
    (p : Bool) :
    cutAt s e (rotatedAction Q p A) = bandAct R p (cutAt s e A) := by
  change _ = rotatedAction R p (cutAt s e A)
  rw [rotatedAction,LinearMap.smul_apply,map_smul,rotatedAction,LinearMap.smul_apply]
  congr 1
  cases p
  · exact word_bracket he A Q R q w
  rw [gradedAction_odd,gradedAction_odd]
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [word_matrix s he,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,← ContinuousLinearMap.adjoint_inner_left,
    word_matrix s he,word_matrix s he,q,← ContinuousLinearMap.star_eq_adjoint,w]
  change ⟪_,Q.act (A.act _)+A.act (Q.act _)⟫_ℂ = _
  have h := Q.dagger.pair
  rw [Continuum.Ops.involution] at h
  rw [inner_add_right,h]

theorem ray_rotated (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 < e) (p : Bool) (A : Ops D) :
    let S := rayAlgebra q.physical hz
    let Q := rayOp q z
    cutAt s e (rotatedAction Q p A) = bandAct (S.cutQ q.cut he.le 0) p (cutAt s e A) ∧
    cutAt s e (rotatedAction Q.dagger p A) = bandAct (S.cutBar q.cut he.le 0) p (cutAt s e A) := by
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
  refine ⟨cut_rotated he A _ _ a ?_ p,cut_rotated he A _ _ b ?_ p⟩
  · rw [adj]
    exact b
  · rw [← adj,star_star,Continuum.Ops.involution]
    exact a

theorem companion_det (hz : det z (perp z) = 1) :
    det (perp z) (perp (perp z)) = 1 := by
  rw [← hz]
  simp [det,perp]
  ring

theorem companion_cut (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 < e) (A : Ops D) :
    let S := rayAlgebra q.physical (companion_det hz)
    cutAt s e (rotatedAction (dottedField q z) true A) =
      bandAct (S.cutBar q.cut he.le 0) true (cutAt s e A) := by
  have h : dottedField q z = (rayOp q (perp z)).dagger :=
    Subtype.ext ((dotted_act q z).trans (ray_dagger q _).symm)
  rw [h]
  exact (ray_rotated q (companion_det hz) he true A).2

theorem test_rotated (m : Motion s) (e : ℝ) (f : CompactTransfer) (R : OpH)
    (comm : ∀ x, Commute ((m.tr e).L x) R ∧ Commute ((m.tr e).R x) R)
    (p : Bool) (A : OpH) :
    operatorTest m e f (bandAct R p A) = bandAct R p (operatorTest m e f A) := by
  rw [tested_block,tested_block,← post_read (bandAct R p) (operatorOrbit m)]
  change offsetRead _ _ _ = offsetRead _ _ _
  unfold offsetRead
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg (fun y => inverseKernel f.test x • y)
  let y := coordinates ((-(2*π)) • x + 0)
  change (m.tr e).orbit (rotatedAction R p A) y = rotatedAction R p ((m.tr e).orbit A y)
  obtain ⟨hl,hr⟩ := comm y
  cases p <;>
    simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,gradedAction_odd,
      Translations.orbit,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_add,add_mul]
  all_goals
    rw [← mul_assoc _ R A,hl.eq,mul_assoc R, mul_assoc R]
    simp only [mul_assoc,hr.eq]

#print axioms XuGap.EnergyUnits.cut_rotated
#print axioms XuGap.EnergyUnits.ray_rotated
#print axioms XuGap.EnergyUnits.companion_det
#print axioms XuGap.EnergyUnits.companion_cut
#print axioms XuGap.EnergyUnits.test_rotated
end EnergyUnits
end XuGap
