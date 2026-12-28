import XuGap.ActualFiniteBandUltralimitNativeWindow
noncomputable section
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0≤e i)
variable (B : NativeCutBlocks S e)

include he in
theorem actualNativeTransfer_of_zeroHighWindows (J : ℕ)
    (hJ : ∀ j≥J+1, ∀ i, nativeWindowData S e B j 0 i=0) :
    ∀ l i, S.cut (e i*(J+2:ℕ)) * B.data l 2 i=B.data l 2 i := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro i
    by_cases h : l≤J+2
    · have hle : e i*(l:ℝ)≤e i*((J+2:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h) (he i)
      rw [← B.left l 2 i,← mul_assoc,S.nested_reverse_actual hle,B.left l 2 i]
    · let j := l-2
      have hj : J+1≤j := by dsimp [j]; omega
      have hj0 : j≠0 := by omega
      have hle : j<l := by dsimp [j]; omega
      have hlj : j+2=l := by dsimp [j]; omega
      have hz := hJ j hj i
      simp only [nativeWindowData,hj0,if_false,if_true,or_true,sub_zero,add_zero,sub_eq_zero] at hz
      rw [hlj] at hz
      rw [hz]
      exact ih j hle i

#print axioms XuGap.ActualUltraPreHilbert.actualNativeTransfer_of_zeroHighWindows
end ActualUltraPreHilbert
end XuGap
