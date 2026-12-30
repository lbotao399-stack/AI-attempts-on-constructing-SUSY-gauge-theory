import XuGap.WardImbalanceSpectrum
import XuGap.WardImbalanceBounds

/-!
# Uniform atom mass gives a quadratic bound for the smaller physical mass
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

theorem bounded_sum {A B u E K : ℝ} (hu : 0 ≤ u)
    (hr : realBounds r m A B u E) (hk : A+B ≤ K)
    (h₀ : 0 ≤ 4*u*K+4*E) (hs : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 64*(u*K+E) := by
  have he : Real.exp (4*u*(A+B)+4*E) ≤ Real.exp (4*u*K+4*E) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hk hu])
  have hl := (quartet_lower r m hm goldStep).trans
    ((quartet_exp r m hm hr).trans (he.trans (exp_small h₀ hs)))
  linarith only [hl]

theorem from_atom {n : ℕ} (hn : 0 < n) {a : ℤ} {q t A B D u E M K : ℝ}
    (hM : 0 < M) (hq : 0 < q) (h₁ : q ≤ 1)
    (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D) (hp : q+1/(n:ℝ) < atom r M a) (hc : phaseSamples r M a n t A B D)
    (hk : (D-Real.log q)/damping t ≤ K) (hu : 0 ≤ u) (hr : realBounds r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (hs : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 64*(u*K+E) :=
  bounded_sum r m hm hu hr ((detected_bound r M hM hn hq h₁ ht hπ hd hp hc).trans hk) h₀ hs

#print axioms XuGap.WardImbalance.bounded_sum
#print axioms XuGap.WardImbalance.from_atom

end XuGap.WardImbalance
