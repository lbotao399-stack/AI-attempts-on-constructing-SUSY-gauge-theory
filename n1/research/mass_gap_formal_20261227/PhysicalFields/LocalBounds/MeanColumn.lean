import LocalBounds.BandAverage
import LocalBounds.MeanKernel

/-!
# A single bounded output column controls the right input

Only the output is compressed before using Hilbert density.
The original two-sided compression reappears at the final input P(e)v.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

open BoostCover (cone shift)

def Compose.meanColumn (m : Motion s) (he : 0 < e) (A : Ops D) (u v : H)
    (x : Spacetime) : ℂ :=
  ⟪u,(m.tr e).L x (ContinuousLinearMap.adjoint (s.rightStar he.le A) (m.U x v))⟫_ℂ

theorem Compose.mean_cont (m : Motion s) (he : 0 < e) (A : Ops D) (u v : H) :
    Continuous (meanColumn m he A u v) := by
  exact continuous_const.inner ((m.tr e).diffL.continuous.clm_apply
    ((ContinuousLinearMap.adjoint (s.rightStar he.le A)).continuous.comp (m.strong v)))

theorem Compose.mean_column_bound (m : Motion s) (he : 0 < e) (A : Ops D) (u v : H)
    (x : Spacetime) :
    ‖meanColumn m he A u v x‖ ≤ (‖u‖ * ‖s.rightStar he.le A‖) * ‖v‖ := by
  unfold meanColumn
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (((m.tr e).L x).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_right ((m.tr e).normL _) (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine ((ContinuousLinearMap.adjoint (s.rightStar he.le A)).le_opNorm _).trans_eq ?_
  rw [ContinuousLinearMap.adjoint.norm_map,m.unit_norm]

theorem Compose.mean_domain (m : Motion s) (he : 0 < e) (A : Ops D)
    (u : H) (w : D) (x : Spacetime) :
    meanColumn m he A u w x =
      ⟪s.cut.core he.le u,m.move (-x) (A.act (m.move x w))⟫_ℂ := by
  unfold meanColumn
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪_,ContinuousLinearMap.adjoint (s.rightStar he.le A) (m.move x w : H)⟫_ℂ = _
  rw [s.left_apply he.le A,← s.cut.hermitian e he.le,m.left _ he]
  rw [← ContinuousLinearMap.adjoint_inner_right,m.unitary]
  rfl

theorem Compose.mean_matrix (m : Motion s) (he : 0 < e) (A : Ops D)
    (u v : H) (x : Spacetime) :
    meanColumn m he A u (s.P e v) x = ⟪u,(m.tr e).orbit (s.compress he.le A) x v⟫_ℂ := by
  unfold meanColumn
  rw [← m.right e he]
  change ⟪u,(m.tr e).L x (ContinuousLinearMap.adjoint (s.rightStar he.le A)
    (s.cut.core he.le ((m.tr e).R x v) : H))⟫_ℂ = _
  rw [s.left_apply]
  rfl

theorem Compose.mean_average (m : Motion s) (he : 0 < e) (A : Ops D)
    (u v : H) (n : ℕ) :
    coneMean (meanColumn m he A u (s.P e v)) n =
      ⟪u,BoostCover.average (bandAction (m.tr e)) n (s.compress he.le A) v⟫_ℂ := by
  let T := bandAction (m.tr e)
  let P := s.compress he.le A
  have hi : Integrable (fun x => cone.normed volume x • T.act (shift n x) P) :=
    BoostCover.bump_integrable (g := fun x => T.act (shift n x) P)
      ((T.cont.comp (BoostCover.shift_cont n)).clm_apply continuous_const)
  change _ = BoostCover.entry u v (BoostCover.average T n P)
  rw [BoostCover.average_apply,← (BoostCover.entry u v).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [BoostCover.map_real,mean_matrix]
  rfl

theorem Compose.mean_density (m : Motion s) (he : 0 < e) (A : Ops D)
    (u : H) (L : Set H) (hd : Dense L)
    (hz : ∀ v ∈ L, Tendsto (coneMean (meanColumn m he A u v)) atTop (𝓝 0)) (v : H) :
    Tendsto (coneMean (meanColumn m he A u v)) atTop (𝓝 0) := by
  refine BoostCover.extend_zero (fun z => coneMean (meanColumn m he A u z))
    (‖u‖ * ‖s.rightStar he.le A‖) ?_ hz (hd v)
  intro z w n
  rw [← mean_sub (mean_cont ..) (mean_cont ..),dist_eq_norm]
  apply mean_bound
  intro x
  simpa only [meanColumn,map_sub,inner_sub_right] using mean_column_bound m he A u (z-w) x

#print axioms XuGap.Compose.mean_cont
#print axioms XuGap.Compose.mean_column_bound
#print axioms XuGap.Compose.mean_domain
#print axioms XuGap.Compose.mean_matrix
#print axioms XuGap.Compose.mean_average
#print axioms XuGap.Compose.mean_density
end XuGap
