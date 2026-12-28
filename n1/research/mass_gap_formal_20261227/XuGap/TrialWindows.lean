import XuGap.WindowTrace
import XuGap.ExactProfileMass

/-!
# Spatial mass bound from trial accuracy in norm

This uses the total square read on a window and does not require
a pointwise convergence rate for the projected samples.
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}
    {C s ε q κ : ℝ} {A : trialMap n}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem plusKernel.window_le (k : plusKernel D K) (h : chargedOverlap D)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) (B : Finset (BoxSite n))
    (hb : ∀ v, opB D v = 0 → ‖windowRead B v‖ ≤ κ * ‖v‖) :
    ∑ x ∈ B, siteMass K x ≤ 2 * κ^2 := by
  obtain ⟨E,e⟩ := modeFrame_exists hd
  have hu (j : FourModes) : ‖windowRead B (modeVector E j)‖^2 ≤ κ^2 := by
    have hz : opB D (modeVector E j) = 0 :=
      congrArg (EuclideanSpace.equiv (FullSlot n) ℂ).symm (e.modes j)
    have hv := pow_le_pow_left₀ (norm_nonneg _) (hb _ hz) 2
    rwa [mul_pow,e.unit_sq j,mul_one] at hv
  have ht := sum_le_sum (s := univ) (fun j _ => hu j)
  rw [k.window_trace h e, sum_const,card_univ,nsmul_eq_mul] at ht
  norm_num [FourModes] at ht
  linarith

theorem fourTrials.window_le (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (k : plusKernel D K) (hs : (1+2*C)*ε < s)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4) (B : Finset (BoxSite n))
    (hq : ∀ z, ‖windowRead B (A z)‖ ≤ q * ‖z‖)
    (hk : 0 ≤ κ) (hm : q + (1+2*C)*ε ≤ κ * (s-(1+2*C)*ε)) :
    ∑ x ∈ B, siteMass K x ≤ 2 * κ^2 :=
  k.window_le h (a.pure m h hs hd).1 B
    (a.detector m h hs hd (windowRead B) (windowRead_contract B) hq hk hm)

theorem fourTrials.retained_lower (a : fourTrials D A s ε) (m : minusFloor D C)
    (h : chargedOverlap D) (k : plusKernel D K) (hn : Even n) (hs : (1+2*C)*ε < s)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4)
    {I : Type} [Fintype I] [DecidableEq I] {bad : I → Finset I}
    {f : I → BoxSite n → ℝ} (hf : TestPartition f)
    (ht : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0)
    {B : I → Finset (BoxSite n)} (hc : CoversDiscarded bad B f)
    (hq : ∀ i z, ‖windowRead (B i) (A z)‖ ≤ q * ‖z‖)
    (hk : 0 ≤ κ) (hm : q + (1+2*C)*ε ≤ κ * (s-(1+2*C)*ε)) :
    2*(1-2*κ^2)*reducedPf D K ≤ outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) := by
  have hr := (a.pure m h hs hd).1
  obtain ⟨hp,hu,hw,hb,_⟩ := k.coarse_exact h hr hf
  rw [k.partition_response h hn hr hf ht]
  apply mul_le_mul_of_nonneg_right _ (k.reduced_pos h hn).le
  apply retained_local_lower hp hu hw (fun i => (hb i).le)
  intro i
  exact (hf.window hc (k.site_frame h hr).positive i).trans
    (a.window_le m h k hs hd (B i) (hq i) hk hm)

end XuGap

#print axioms XuGap.plusKernel.window_le
#print axioms XuGap.fourTrials.window_le
#print axioms XuGap.fourTrials.retained_lower
