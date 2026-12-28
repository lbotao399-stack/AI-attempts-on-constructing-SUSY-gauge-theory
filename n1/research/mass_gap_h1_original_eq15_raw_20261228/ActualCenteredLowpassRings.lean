import XuGap.ActualCenteredShellRecover
import XuGap.ActualTransferLowpass
import XuGap.CenterSum
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Momentum→H→L[ℂ] H} {E : ℝ} (h : RegularBand A) (b : TransferBand E A)

include h b in
theorem actualCentered_lowpass_ofRings {C : ℝ} (hR : ∀ τ:ℝ,0<τ→‖shellRead centerRing.test τ A‖≤C*√τ)
    (hConst : ∀ (τ:ℝ),0<τ→∀ u v:H,
      ExcludesConstant (fun x=>⟪u,shellRead centerTest.test τ (fun y=>A (x+y)) v⟫_ℂ))
    {τ : ℝ} (ht : 0<τ) (g : 𝓢(Momentum,ℂ)) (hg : ∀ k,g k≠0→‖k‖≤4) :
    ‖shellRead g τ A‖≤shellCost g*(2*C*√τ) := by
  have hh (j : ℕ) (x : Momentum) : ‖shellRead centerTest.test (shrinkingTransfer τ j)
        (fun y=>A (x+y))-shellRead centerTest.test (shrinkingTransfer τ (j+1)) (fun y=>A (x+y))‖≤
      (C*√τ)*(1/2:ℝ)^j := by
    rw [b.translate h,b.translate h,← map_sub,shrinkingTransfer_succ,b.step]
    have z := hR _ (shrinkingTransfer_pos ht j)
    have heq : √(shrinkingTransfer τ j)=√τ*(1/2:ℝ)^j := by
      have hs (n:ℕ) : √((1/4:ℝ)^n)=(1/2:ℝ)^n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ,Real.sqrt_mul (pow_nonneg (by norm_num : 0≤(1/4:ℝ)) _),ih,pow_succ]
          have h4 : √(4:ℝ)=2 := by
            have h := Real.sqrt_sq (by norm_num : 0≤(2:ℝ))
            norm_num at h ⊢
            exact h
          norm_num [h4]
      rw [shrinkingTransfer,Real.sqrt_mul ht.le,hs]
    rw [heq,← mul_assoc] at z
    exact ((b.shift x).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (b.norm x)).trans z)
  have hz := (actualCenteredShell_recover h centerTest.test (shrinkingTransfer_pos ht)
    (shrinkingTransfer_limit τ) (fun j=>hConst _ (shrinkingTransfer_pos ht j))
    (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1) hh).2 0
  rw [show shrinkingTransfer τ 0=τ by simp [shrinkingTransfer],pow_zero,mul_one] at hz
  refine (actualTransfer_lowpass b h g τ hg).trans (mul_le_mul_of_nonneg_left (hz.trans_eq ?_) (shellCost_nonneg g))
  ring

#print axioms XuGap.actualCentered_lowpass_ofRings
end XuGap