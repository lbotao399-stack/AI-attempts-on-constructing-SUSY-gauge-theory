import XuGap.WardMassOrderWindow

/-!
# A strictly finite threshold with ties and measurement slack
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
open XuGap.WardImbalance
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem reversed_window (hs : small v h) (L : ℕ) {c p : ℝ}
    (hr : Real.exp c * (curvature r v h * (p + attenuation h L)^2) < reversal r v h c) :
    p < window r (Real.sqrt v) (central L) := by
  apply force_window r hs.1 L (h := h)
  by_contra! he
  have hd := damped_nn r v h
  have hz := curve_pos r hs
  have hu := compare_damped r hs c
  exact not_lt.mpr (hu.trans (by gcongr)) hr

theorem reversed_tail (hs : small v h) (L : ℕ) {m c : ℝ} (hm : 0 < m)
    {n : ℕ} (hn : 0 < n) {A B : ℂ} {q t D u E K : ℝ}
    (hq : 0 < q) (h₁ : q ≤ 1)
    (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D)
    (hr : Real.exp c * (curvature r v h *
      (((central L).card:ℝ)*(q+1/(n:ℝ)) + attenuation h L)^2) < reversal r v h c)
    (hc : sampleBounds r (Real.sqrt v) A B D t n)
    (hk : (D-Real.log q)/damping t ≤ K)
    (hu : 0 ≤ u) (hrays : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (he : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * strong r m goldStep ≤ 256*(u*K+E) :=
  sector_tail r m hm hn (Real.sqrt_pos.mpr hs.1) hq h₁ ht hπ hd
    (reversed_window r hs L hr) hc hk hu hrays h₀ he

#print axioms XuGap.WardMassOrder.reversed_window
#print axioms XuGap.WardMassOrder.reversed_tail

end XuGap.WardMassOrder
