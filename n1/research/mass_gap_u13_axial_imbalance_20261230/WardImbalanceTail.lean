import XuGap.WardImbalanceStrong
import XuGap.WardImbalanceWindow
import XuGap.WardImbalanceConverse

/-!
# From one positive atom to an exponential tail with a converse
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

theorem strong_exp {A B : ℂ} {u E K : ℝ} (hu : 0 ≤ u) (hk : A.re+B.re ≤ K)
    (hr : fourRays r m A B u E) :
    goldStep^2 * strong r m goldStep ≤ 32*(Real.exp (4*u*K+4*E)-1) := by
  have he : Real.exp (4*u*(A.re+B.re)+4*E) ≤ Real.exp (4*u*K+4*E) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hk hu])
  have hl := (quartet_exp r m hm (rays_real r m hm hr)).trans he
  linarith only [paid_by_quartet r m hm goldStep,hl]

theorem sector_tail {n : ℕ} (hn : 0 < n) {S : Finset ℤ} {A B : ℂ} {q t D u E M K : ℝ}
    (hM : 0 < M) (hq : 0 < q) (h₁ : q ≤ 1)
    (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D) (hp : (S.card:ℝ)*(q+1/(n:ℝ)) < window r M S)
    (hc : sampleBounds r M A B D t n)
    (hk : (D-Real.log q)/damping t ≤ K)
    (hu : 0 ≤ u) (hr : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (hs : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * strong r m goldStep ≤ 256*(u*K+E) := by
  obtain ⟨a,_,ha⟩ := window_witness r M hM S _ hp
  have hc' := all_projections r M hM hc a
  have h := (detected_bound r M hM hn hq h₁ ht hπ hd ha hc').trans hk
  linarith only [strong_exp r m hm hu h hr,exp_small h₀ hs]

theorem converse_tail {A B : ℂ} {u K V F M : ℝ} (hu : 0 < u)
    (hp : arc r m (u*A) (u*B) (u*K) (Real.pi/2))
    (hv : moment r m ≤ u*V) (hs : u*V ≤ 1)
    (hM : 0 < M) (hr : fourRays r M A B 1 F) :
    goldStep^2 * strong r M goldStep ≤ 32*(Real.exp (4*(K/2+V)+4*F)-1) := by
  have h := moment_controls r m hm hu hp hv hs
  simpa only [mul_one] using strong_exp r M hM zero_le_one h hr

#print axioms XuGap.WardImbalance.strong_exp
#print axioms XuGap.WardImbalance.sector_tail
#print axioms XuGap.WardImbalance.converse_tail

end XuGap.WardImbalance
