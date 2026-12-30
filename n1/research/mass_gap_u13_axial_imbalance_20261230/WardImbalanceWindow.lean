import XuGap.WardImbalanceSamples

/-!
# Any finite list of sectors with sufficient total mass
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def window (S : Finset ℤ) :=
  ∫ U, if indexValue r U ∈ S then (1:ℝ) else 0 ∂law r m

variable (hm : 0 < m)
include hm

theorem window_eq (S : Finset ℤ) : window r m S = ∑ a ∈ S, atom r m a := by
  unfold atom window
  rw [← integral_finset_sum _ (fun a _ => spot_int r m hm a)]
  apply integral_congr_ae
  filter_upwards with U
  simp only [spot_equal,Finset.sum_ite_eq]

theorem window_witness (S : Finset ℤ) (c : ℝ) (h : (S.card:ℝ)*c < window r m S) :
    ∃ a ∈ S, c < atom r m a := by
  rw [window_eq r m hm] at h
  by_contra! hf
  have hb := Finset.sum_le_sum hf
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  exact (not_le.mpr h) hb

theorem probe_window {n : ℕ} (hn : 0 < n) {S : Finset ℤ} {A B : ℂ} {q t D u E M K : ℝ}
    (hM : 0 < M) (hq : 0 < q) (h₁ : q ≤ 1)
    (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D) (hp : (S.card:ℝ)*(q+1/(n:ℝ)) < window r M S)
    (hc : sampleBounds r M A B D t n)
    (hk : (D-Real.log q)/damping t ≤ K)
    (hu : 0 ≤ u) (hr : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (hs : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 64*(u*K+E) := by
  obtain ⟨a,_,ha⟩ := window_witness r M hM S _ hp
  exact probe_sector r m hm hn hM hq h₁ ht hπ hd ha hc hk hu hr h₀ hs

#print axioms XuGap.WardImbalance.window
#print axioms XuGap.WardImbalance.window_eq
#print axioms XuGap.WardImbalance.window_witness
#print axioms XuGap.WardImbalance.probe_window

end XuGap.WardImbalance
