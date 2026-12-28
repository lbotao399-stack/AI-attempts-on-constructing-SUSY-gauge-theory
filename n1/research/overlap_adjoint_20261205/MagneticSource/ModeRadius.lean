import PointEstimate
import FlatKernel

/-!
# A radius weight that also pays the exceptional zero frequency
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

def modeSize (k : FlatSite n) : ℝ :=
  if k = 0 then n else Real.sqrt (freqEnergy k)⁻¹

omit [NeZero n] in
theorem modeSize_nonneg (k : FlatSite n) : 0 ≤ modeSize k := by
  unfold modeSize
  split <;> positivity

theorem modeSize_zero (n : ℕ) [NeZero n] : modeSize (0 : FlatSite n) = n := by
  simp [modeSize]

omit [NeZero n] in
theorem modeSize_sq (k : FlatSite n) (h : k ≠ 0) : modeSize k ^ 2 = (freqEnergy k)⁻¹ := by
  rw [modeSize,if_neg h,Real.sq_sqrt (inv_nonneg.mpr (freqEnergy_nonneg k))]

theorem modeSize_bound (k : FlatSite n) : modeSize k ≤ n := by
  by_cases e : k = 0
  · rw [e,modeSize_zero]
  have a : 1 ≤ (ActualNativeInverseSum.radius (liftFreq k):ℝ) := by exact_mod_cast liftFreq_radius_pos k e
  apply le_of_sq_le_sq _ (by positivity)
  rw [modeSize_sq k e,←one_div]
  apply (div_le_iff₀ (show 0 < freqEnergy k from freq_positive k e)).mpr
  exact le_trans (by nlinarith only [a] : 1 ≤ 16*(ActualNativeInverseSum.radius (liftFreq k):ℝ)^2) (freq_comparison k)

theorem modeSize_second (n : ℕ) [NeZero n] :
    ∑ k : FlatSite n, modeSize k^2 ≤ 6*(n:ℝ)^4 := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  have b : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ a (by decide)
  have p : (∑ k ∈ (univ : Finset (FlatSite n)).erase 0, modeSize k ^ 2) ≤ 5*(n:ℝ)^4 := by
    rw [Finset.sum_congr rfl (fun k h => modeSize_sq k (ne_of_mem_erase h))]
    exact inverse_energy_sum
  rw [←add_sum_erase _ _ (mem_univ (0:FlatSite n)),modeSize_zero]
  linarith only [b,p]

theorem modeSize_sixth (n : ℕ) [NeZero n] :
    ∑ k : FlatSite n, modeSize k^6 ≤ 2*(n:ℝ)^6 := by
  have p : (∑ k ∈ (univ : Finset (FlatSite n)).erase 0, modeSize k ^ 6) ≤ 5/128*(n:ℝ)^6 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) inverse_sixth
    intro k h
    rw [show 6=2*3 from rfl,pow_mul,modeSize_sq k (ne_of_mem_erase h)]
  rw [←add_sum_erase _ _ (mem_univ (0:FlatSite n)),modeSize_zero]
  linarith only [p,show 0 ≤ (n:ℝ)^6 by positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.modeSize_nonneg
#print axioms XuGap.MagneticGrid.modeSize_zero
#print axioms XuGap.MagneticGrid.modeSize_sq
#print axioms XuGap.MagneticGrid.modeSize_bound
#print axioms XuGap.MagneticGrid.modeSize_second
#print axioms XuGap.MagneticGrid.modeSize_sixth
