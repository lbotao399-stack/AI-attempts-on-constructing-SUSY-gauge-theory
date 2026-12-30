import XuGap.WardImbalanceArc
import XuGap.WardImbalanceAtom

/-!
# A sector of fixed positive mass at the probe bounds the physical second moment
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def sampleBounds (A B : ℂ) (D t : ℝ) (n : ℕ) :=
  ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
    arc r m A B D (tone t i j)

variable (hm : 0 < m)
include hm

theorem all_projections {n : ℕ} {A B : ℂ} {D t : ℝ}
    (hc : sampleBounds r m A B D t n) (a : ℤ) :
    phaseSamples r m a n t A.re B.re D := by
  intro i hi j hj hne
  exact (le_abs_self _).trans (arc_norm r m hm (hc i hi j hj hne) a)

theorem probe_sector {n : ℕ} (hn : 0 < n) {a : ℤ} {A B : ℂ} {q t D u E M K : ℝ}
    (hM : 0 < M) (hq : 0 < q) (h₁ : q ≤ 1)
    (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D) (hp : q+1/(n:ℝ) < atom r M a)
    (hc : sampleBounds r M A B D t n)
    (hk : (D-Real.log q)/damping t ≤ K)
    (hu : 0 ≤ u) (hr : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (hs : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 64*(u*K+E) :=
  from_atom r m hm hn hM hq h₁ ht hπ hd hp (all_projections r M hM hc a)
    hk hu (rays_real r m hm hr) h₀ hs

#print axioms XuGap.WardImbalance.sampleBounds
#print axioms XuGap.WardImbalance.all_projections
#print axioms XuGap.WardImbalance.probe_sector

end XuGap.WardImbalance
