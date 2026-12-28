import XuGap.ContinuumSector
import XuGap.ComplexBall

/-!
# Translated bounded operators on the common spectral representation

The full operator orbit is only strongly continuous in general.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

def JointSpectrum.move (x : Momentum) := S.U (splitPosition x)

theorem JointSpectrum.move_zero : S.move 0 = 1 := S.U_zero

theorem JointSpectrum.move_add (x y : Momentum) : S.move (x+y) = S.move x * S.move y :=
  S.U_add (splitPosition x) (splitPosition y)

theorem JointSpectrum.move_inner (x : Momentum) (u v : H) :
    ⟪S.move x u,v⟫_ℂ = ⟪u,S.move (-x) v⟫_ℂ := S.U_adjoint _ _ _

theorem JointSpectrum.move_contract (x : Momentum) : ‖S.move x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul,JointSpectrum.move,S.unitary]

theorem JointSpectrum.move_strong (v : H) : Continuous (fun x => S.move x v) :=
  (S.U_strong v).comp splitPosition_continuous

theorem JointSpectrum.move_cont {α : Type*} [TopologicalSpace α]
    {f : α → H} {x : α → Momentum} (hx : Continuous x) (hf : Continuous f) :
    Continuous (fun t => S.move (x t) (f t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ha := tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto t)
  have hb := tendsto_iff_norm_sub_tendsto_zero.mp (((S.move_strong (f t)).comp hx).tendsto t)
  have h := ha.add hb
  rw [zero_add] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.move (x s) (f t)) _).trans ?_
  rw [← map_sub,JointSpectrum.move,S.unitary]
  exact le_rfl

def JointSpectrum.transport (x : Momentum) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (S.move x) (S.move (-x))

theorem JointSpectrum.transport_apply (x : Momentum) (Y : H →L[ℂ] H) :
    S.transport x Y = S.move x * Y * S.move (-x) := rfl

theorem JointSpectrum.transport_zero (Y : H →L[ℂ] H) : S.transport 0 Y = Y := by
  rw [S.transport_apply,neg_zero,S.move_zero,one_mul,mul_one]

theorem JointSpectrum.transport_add (x y : Momentum) (Y : H →L[ℂ] H) :
    S.transport (x+y) Y = S.transport x (S.transport y Y) := by
  simp only [S.transport_apply,neg_add_rev,S.move_add,mul_assoc]

theorem JointSpectrum.transport_norm (x : Momentum) : ‖S.transport x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Y
  rw [S.transport_apply,one_mul]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (S.move_contract _)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.move_contract _))))

theorem JointSpectrum.transport_bound (x : Momentum) (Y : H →L[ℂ] H) :
    ‖S.transport x Y‖ ≤ ‖Y‖ :=
  ((S.transport x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.transport_norm x))

theorem JointSpectrum.transport_cont (Y : H →L[ℂ] H) (v : H) :
    Continuous (fun x => S.transport x Y v) :=
  S.move_cont (x := id) continuous_id (f := fun x => Y (S.move (-x) v))
    (Y.continuous.comp ((S.move_strong _).comp continuous_neg))

theorem JointSpectrum.transport_cut (x : Momentum) (e : ℝ) (Y : H →L[ℂ] H) :
    S.transport x (compressed (S.cut e) Y) = compressed (S.cut e) (S.transport x Y) := by
  have h (z : Momentum) : Commute (S.move z) (S.cut e) := S.U_cut _ _
  simp only [S.transport_apply,compressed,mul_assoc]
  rw [← mul_assoc (S.move x) (S.cut e),(h x).eq,mul_assoc,(h (-x)).symm.eq]

theorem JointSpectrum.transport_unit (x : Momentum) : S.transport x 1 = 1 := by
  rw [S.transport_apply,mul_one,← S.move_add,add_neg_cancel,S.move_zero]

#print axioms XuGap.JointSpectrum.move_zero
#print axioms XuGap.JointSpectrum.move_add
#print axioms XuGap.JointSpectrum.move_inner
#print axioms XuGap.JointSpectrum.move_contract
#print axioms XuGap.JointSpectrum.move_strong
#print axioms XuGap.JointSpectrum.move_cont
#print axioms XuGap.JointSpectrum.transport_apply
#print axioms XuGap.JointSpectrum.transport_zero
#print axioms XuGap.JointSpectrum.transport_add
#print axioms XuGap.JointSpectrum.transport_norm
#print axioms XuGap.JointSpectrum.transport_bound
#print axioms XuGap.JointSpectrum.transport_cont
#print axioms XuGap.JointSpectrum.transport_cut
#print axioms XuGap.JointSpectrum.transport_unit

end XuGap
