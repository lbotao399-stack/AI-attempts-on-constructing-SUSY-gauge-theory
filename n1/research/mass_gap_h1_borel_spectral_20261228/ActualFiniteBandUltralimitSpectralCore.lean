import XuGap.ActualFiniteBandUltralimitSpectralSandwich
import XuGap.ActualFiniteBandUltralimitJointSpectrum

/-! The true joint-spectral finite-band core is exactly the auxiliary
finite-band core as an algebraic union, with one-band slack. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualAuxCut_core_eq (T : JointSpectrum (Hilbert U S e he))
    (hr : ∀ f (hf : BoundedSymbol f), Continuous f → T.read f = readBounded U S e he f hf)
    (hp : ∀ n, 0 < e n) (x : Hilbert U S e he) :
    (∃ n : ℕ, scaledCut U S e he n (Nat.cast_nonneg n) x = x) ↔
      ∃ n : ℕ, T.cut n x = x := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := DFunLike.congr_fun
      (actualAuxCut_left_sandwich U S e he T hr n (Nat.cast_nonneg n) hp) x
    rw [ContinuousLinearMap.mul_apply,hn] at h
    exact h
  · rintro ⟨n,hn⟩
    refine ⟨n+1,?_⟩
    have h := DFunLike.congr_fun
      (actualAuxCut_right_sandwich U S e he T hr n 1 (Nat.cast_nonneg n) (by norm_num) hp) x
    rw [ContinuousLinearMap.mul_apply,hn] at h
    simpa only [Nat.cast_add,Nat.cast_one] using h


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualAuxCut_core_eq
end XuGap
