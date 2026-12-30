import XuGap.WardImbalanceReverse
import XuGap.WardImbalanceArc

/-!
# A physical bound implies a bound on the probe coefficient
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem loss_controls {A B : ℂ} {u K H : ℝ} (hu : 0 < u)
    (hp : arc r m (u*A) (u*B) (u*K) (Real.pi/2))
    (hd : bias r m ≤ u*H) (hs : u*H ≤ 1/2) :
    A.re+B.re ≤ K/2+2*H := by
  have hb := bias_nn r m hm
  unfold bias at hb hd
  have ht := half_arc r m hm hp
  unfold phaseBound at ht
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,
    show -4*(u*(A.re+B.re)) = -4*u*(A.re+B.re) by ring] at ht
  exact ratio_reverse hu (by linarith only [hd,hs]) (by linarith only [hb]) hd ht

theorem moment_controls {A B : ℂ} {u K V : ℝ} (hu : 0 < u)
    (hp : arc r m (u*A) (u*B) (u*K) (Real.pi/2))
    (hv : moment r m ≤ u*V) (hs : u*V ≤ 1) :
    A.re+B.re ≤ K/2+V := by
  have hd : bias r m ≤ u*(V/2) := by linarith only [bias_le_moment r m hm,hv]
  have h := loss_controls r m hm hu hp hd (by linarith only [hs])
  linarith only [h]

#print axioms XuGap.WardImbalance.loss_controls
#print axioms XuGap.WardImbalance.moment_controls

end XuGap.WardImbalance
