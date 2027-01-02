import PriceFace
import YM.Extra.WILSON_STARTUP.Ink

/-! # Adding the hard Wilson action correction with its actual coefficient -/
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Function YM YM.WilsonStartup YM.Lattice YM.RG YM.Wilson
open scoped ContDiff
noncomputable section
variable {G : Gauge} {n : Side} {f : ℝ → ℝ}

def priceCorrection (G : Gauge) (f : ℝ → ℝ) (c : ℝ) (p : WilsonStartup.Cell n) :=
  priceFace G f p - c • residual G p

theorem priceCorrection_regular (G : Gauge) (hf : ContDiff ℝ ∞ f)
    (p : WilsonStartup.Cell n) (b : BudgetPoint) (c : ℝ) :
    b.Regular (touched p) (priceCorrection G f c p) := by
  have h := priceFace_regular G hf p b
  have g := Start.times_reg c (residual_regular (G:=G) p b)
  have hd (U : Config G n) (he : Healthy b.threshold (touched p) U) :
      ContDiffAt ℝ (b.order : ℕ∞) (priceCorrection G f c p ∘ increment U) 0 :=
    (h.smooth U he).sub (g.smooth U he)
  refine ⟨fun U V he => ?_,h.borel.sub g.borel,fun a U => ?_,hd,fun U hu a l hl =>
    Next.Foundations.left_has a hl (hd U hu)⟩
  · exact congrArg₂ (· - ·) (h.sites U V he) (g.sites U V he)
  · exact congrArg₂ (· - ·) (h.symmetry a U) (g.symmetry a U)

theorem priceCorrection_left (hf : ContDiff ℝ ∞ f)
    (p : WilsonStartup.Cell n) (c : ℝ) (l : List (Directions G n)) (U : Config G n) :
    leftDerivs (priceCorrection G f c p) l U =
      leftDerivs (priceFace G f p) l U - c * leftDerivs (residual G p) l U := by
  induction l generalizing U with
  | nil => rfl
  | cons A l ih =>
    have hF := Next.Foundations.left_has (f:=priceFace G f p) (l:=l) (U:=U) A
      (Nat.lt_succ_self l.length) ((priceFace_smooth hf p U).of_le (m:=(↑(l.length+1):ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hG := Next.Foundations.left_has (f:=residual G p) (l:=l) (U:=U) A
      (Nat.lt_succ_self l.length) ((residual_smooth p U).of_le (m:=(↑(l.length+1):ℕ∞)) le_top).contDiffAt
    rw [leftDerivs]
    simp only [ih]
    exact (hF.sub (hG.const_mul c)).deriv

theorem priceCorrection_flat (G : Gauge) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (p : WilsonStartup.Cell n) (c : ℝ) :
    FlatAt 4 (priceCorrection G f c p ∘ increment 1) 0 := by
  intro i hi
  have hF := ((priceFace_smooth hf p (1:Config G n)).of_le
    (m:=(i:ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x:=0)
  have hG := ((residual_smooth p (1:Config G n)).of_le
    (m:=(i:ℕ∞)) le_top).contDiffAt (x:=0)
  change iteratedFDeriv ℝ i ((priceFace G f p ∘ increment 1) - c • (residual G p ∘ increment 1)) 0 = 0
  have hG' : ContDiffAt ℝ i (c • (residual G p ∘ increment 1)) 0 := hG.const_smul c
  rw [iteratedFDeriv_sub_apply hF hG',iteratedFDeriv_const_smul_apply (a:=c) hG,
    priceFace_four G hf hf0 hf1 p i hi,residual_flat p i (by omega),smul_zero,sub_zero]

end
end Paper.Occupied
