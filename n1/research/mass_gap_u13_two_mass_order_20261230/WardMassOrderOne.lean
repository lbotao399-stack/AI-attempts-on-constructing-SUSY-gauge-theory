import XuGap.WardMassOrderCriterion
import XuGap.WardMassOrderOther
import XuGap.WardMassOrderLowerClip

/-!
# One bounded original endpoint read and a quantitative converse
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
open XuGap.WardImbalance
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem cap_other (hs : small v h) (c : ℝ) :
    reversal r v h c ≤ capped r v h * (1+Real.exp c * curvature r v h) := by
  have he : curvature r v (-h) = curvature r v h := by
    rw [curvature,curvature,pairTotal,pairTotal,neg_neg,mul_comm (endpoint r v h)]
  have hu := cap_reverse r (small_neg hs) c
  rw [reversal_neg,neg_neg,he] at hu
  exact hu

theorem bounded_window (hs : small v h) (L : ℕ) {p : ℝ}
    (hr : p + attenuation h L < capped r v h) :
    p < window r (Real.sqrt v) (central L) :=
  force_window r hs.1 L (hr.trans_le (cap_damped r hs))

theorem single_tail (hs : small v h) (L : ℕ) {m : ℝ} (hm : 0 < m)
    {n : ℕ} (hn : 0 < n) {A B : ℂ} {q t D u E K : ℝ}
    (hq : 0 < q) (h₁ : q ≤ 1)
    (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D)
    (hr : ((central L).card:ℝ)*(q+1/(n:ℝ)) + attenuation h L < capped r v h)
    (hc : sampleBounds r (Real.sqrt v) A B D t n)
    (hk : (D-Real.log q)/damping t ≤ K)
    (hu : 0 ≤ u) (hrays : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (he : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * strong r m goldStep ≤ 256*(u*K+E) :=
  sector_tail r m hm hn (Real.sqrt_pos.mpr hs.1) hq h₁ ht hπ hd
    (bounded_window r hs L hr) hc hk hu hrays h₀ he

#print axioms XuGap.WardMassOrder.cap_other
#print axioms XuGap.WardMassOrder.bounded_window
#print axioms XuGap.WardMassOrder.single_tail

end XuGap.WardMassOrder
