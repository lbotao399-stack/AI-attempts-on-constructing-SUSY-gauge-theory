import XuGap.ReducedBounds
import XuGap.GradeRange

/-!
# An operator-norm ball around a reference overlap

Only the reference is tested on negative chirality. The estimate
for a neighbouring determinant uses the reference reduced Pfaffian.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D E K L : CBlock (FullSlot n)} {C θ : ℝ}
local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem norm_from_difference (he : ‖D-E‖ ≤ θ) (v : SpinSpace (FullSlot n)) :
    ‖opB D v‖ ≤ ‖opB E v‖ + θ * ‖v‖ := by
  have hv := (opB (D-E)).le_opNorm v
  rw [← Matrix.cstar_norm_def,map_sub,ContinuousLinearMap.sub_apply] at hv
  exact (le_trans (by rw [add_comm,sub_add_cancel] : ‖opB D v‖ ≤
    ‖opB E v + (opB D v - opB E v)‖) (norm_add_le _ _)).trans
    (add_le_add le_rfl (hv.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))))

theorem minusFloor.relative (m : minusFloor D C) (he : ‖D-E‖ ≤ θ)
    (v : SpinSpace (FullSlot n)) (hv : opB (spinGrade n) v = -v) :
    (1-C*θ) * ‖opB D v‖ ≤ ‖opB E v‖ := by
  have ht := (norm_nonneg _).trans he
  linarith only [norm_from_difference he v, mul_le_mul_of_nonneg_left (m.lower v hv) ht]

theorem minusFloor.near (m : minusFloor D C) (he : ‖D-E‖ ≤ θ)
    (hc : C*θ < 1) : minusFloor E (C/(1-C*θ)) := by
  have hp := sub_pos.mpr hc
  refine ⟨div_nonneg m.nonneg hp.le,?_⟩
  intro v hv
  apply (m.lower v hv).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left
    (m.relative he v hv) m.nonneg)

theorem minusFloor.pf_near (m : minusFloor D C) (k : plusKernel D K)
    (h : chargedOverlap D) (l : plusKernel E L) (g : chargedOverlap E) (hn : Even n)
    (he : ‖D-E‖ ≤ θ) (hc : C*θ ≤ 1) :
    (1-C*θ)^(6*n^4) * reducedPf D K ≤ reducedPf E L :=
  k.relative_pf h l g hn (sub_nonneg.mpr hc) (m.relative he)

end XuGap

#print axioms XuGap.norm_from_difference
#print axioms XuGap.minusFloor.relative
#print axioms XuGap.minusFloor.near
#print axioms XuGap.minusFloor.pf_near
