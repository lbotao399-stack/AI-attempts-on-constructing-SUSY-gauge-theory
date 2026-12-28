import XuGap.FourTrials
import XuGap.QuartetDensity

/-!
# Quantitative recovery of the full zero space from four trials

The only dimension input here is an upper bound. A detector is
any contraction from the physical spinor space, including a
projection to a spatial subset.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)} {C s ε : ℝ}
    {A : trialMap n}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem fourTrials.pure (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (hs : (1+2*C)*ε < s)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4) : pureQuartet D :=
  ⟨le_antisymm hd (a.four_le m h hs),m.pure h⟩

theorem fourTrials.recover (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (k : plusKernel D K) (hs : (1+2*C)*ε < s)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4)
    (v : SpinSpace (FullSlot n)) (hv : opB D v = 0) :
    ∃ z, opB K (A z) = v := by
  have he : finrank ℂ (SpinSpace (Fin 4)) = finrank ℂ (LinearMap.ker D.mulVecLin) := by
    rw [(a.pure m h hs hd).1]
    simp [SpinSpace]
  have ht := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (a.injective m h k hs)
  let e := EuclideanSpace.equiv (FullSlot n) ℂ
  have hw : e v ∈ LinearMap.ker D.mulVecLin := congrArg e hv
  obtain ⟨z,hz⟩ := ht ⟨_,hw⟩
  exact ⟨z, e.injective (congrArg Subtype.val hz)⟩

theorem fourTrials.detector (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (hs : (1+2*C)*ε < s)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : SpinSpace (FullSlot n) →ₗ[ℂ] Y) (ht : ∀ v, ‖T v‖ ≤ ‖v‖)
    {q κ : ℝ} (hq : ∀ z, ‖T (A z)‖ ≤ q * ‖z‖)
    (hk : 0 ≤ κ) (hm : q + (1+2*C)*ε ≤ κ * (s-(1+2*C)*ε))
    (v : SpinSpace (FullSlot n)) (hv : opB D v = 0) :
    ‖T v‖ ≤ κ * ‖v‖ := by
  obtain ⟨K,k⟩ := plusKernel_exists (m.pure h)
  obtain ⟨z,rfl⟩ := a.recover m h k hs hd v hv
  have he := norm_sub_le (T (A z)) (T (A z - opB K (A z)))
  rw [map_sub, sub_sub_cancel, ← map_sub] at he
  apply (he.trans (add_le_add (hq z) ((ht _).trans (a.close m h k z)))).trans
  rw [← add_mul]
  apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.projected_lower m h k z) hk

end XuGap

#print axioms XuGap.fourTrials.pure
#print axioms XuGap.fourTrials.recover
#print axioms XuGap.fourTrials.detector
