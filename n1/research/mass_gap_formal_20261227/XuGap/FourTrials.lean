import XuGap.GradeRange

/-!
# Four approximate columns force at least four exact zero modes

The trial matrix is arbitrary. It suffices to control its lower
norm and residual on the whole four-dimensional source space.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)} {C s ε : ℝ}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

abbrev trialMap (n : ℕ) [NeZero n] :=
  SpinSpace (Fin 4) →ₗ[ℂ] SpinSpace (FullSlot n)

structure fourTrials (D : CBlock (FullSlot n)) (A : trialMap n) (s ε : ℝ) : Prop where
  lower : ∀ z, s * ‖z‖ ≤ ‖A z‖
  error : ∀ z, ‖opB D (A z)‖ ≤ ε * ‖z‖

variable {A : trialMap n}

theorem fourTrials.close (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (k : plusKernel D K) (z : SpinSpace (Fin 4)) :
    ‖A z - opB K (A z)‖ ≤ ((1+2*C)*ε)*‖z‖ := by
  rw [mul_assoc]
  exact (m.distance h k _).trans (mul_le_mul_of_nonneg_left (a.error z)
    (by linarith only [m.nonneg]))

theorem fourTrials.projected_lower (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (k : plusKernel D K) (z : SpinSpace (Fin 4)) :
    (s-(1+2*C)*ε)*‖z‖ ≤ ‖opB K (A z)‖ := by
  have hx := norm_add_le (opB K (A z)) (A z - opB K (A z))
  rw [add_comm, sub_add_cancel] at hx
  linarith only [hx,a.lower z,a.close m h k z]

def trialKernel (A : trialMap n) (k : plusKernel D K) :
    SpinSpace (Fin 4) →ₗ[ℂ] LinearMap.ker D.mulVecLin :=
  (((EuclideanSpace.equiv (FullSlot n) ℂ).toLinearEquiv.toLinearMap.comp
    (opB K).toLinearMap).comp A).codRestrict _ (by
      intro z
      change D *ᵥ (K *ᵥ fun i => A z i) = 0
      rw [mulVec_mulVec,k.null,zero_mulVec])

theorem fourTrials.injective (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (k : plusKernel D K) (hs : (1+2*C)*ε < s) :
    Function.Injective (trialKernel A k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have he : opB K (A z) = 0 := by
    apply (EuclideanSpace.equiv (FullSlot n) ℂ).injective
    exact congrArg Subtype.val hz
  have hl := a.projected_lower m h k z
  rw [he,norm_zero] at hl
  by_contra hv
  exact not_le.mpr (mul_pos (sub_pos.mpr hs) (norm_pos_iff.mpr hv)) hl

theorem fourTrials.four_le (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (hs : (1+2*C)*ε < s) :
    4 ≤ finrank ℂ (LinearMap.ker D.mulVecLin) := by
  obtain ⟨K,k⟩ := plusKernel_exists (m.pure h)
  have hr := LinearMap.finrank_le_finrank_of_injective (a.injective m h k hs)
  simpa [SpinSpace] using hr

end XuGap

#print axioms XuGap.fourTrials.close
#print axioms XuGap.fourTrials.projected_lower
#print axioms XuGap.fourTrials.injective
#print axioms XuGap.fourTrials.four_le
