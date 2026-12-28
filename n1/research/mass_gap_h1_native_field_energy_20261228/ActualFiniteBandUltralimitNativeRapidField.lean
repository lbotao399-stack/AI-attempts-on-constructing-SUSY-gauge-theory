import XuGap.ActualFiniteBandUltralimitNativeField
import XuGap.ActualFiniteBandUltralimitTrueBandWindow
import XuGap.ActualRapidBandMap

/-! The actual native output columns define a linear field on the true
rapid spectral domain under the original row/column estimates (13).
The exact value on each genuine spectral band is the same native
finite-band output limit. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e) (hp : ∀ n, 0 < e n)

def nativeTrueColumn (k : ℕ) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  (nativeActualLimitBlocks U S e he B).out (k+2) *
    (actualJointSpectrum U S e he hp).resolution.band k

def nativeRapidField (hsize : ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ k,
    ‖nativeTrueColumn U S e he B hp k‖ ≤ C*(1+(k:ℝ))^m)
    (hrapid : ∀ p : ℕ, ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ (j k : ℕ) (v : Hilbert U S e he),
      (1+(j:ℝ))^p * ‖(actualJointSpectrum U S e he hp).resolution.band j
        (nativeTrueColumn U S e he B hp k v)‖ ≤ C*(1+(k:ℝ))^m*‖v‖) :
    ActualRapidBandMap (actualJointSpectrum U S e he hp).resolution where
  column := nativeTrueColumn U S e he B hp
  size := hsize
  rapid := hrapid

theorem nativeTrueColumn_band (k : ℕ) (v : Hilbert U S e he) :
    nativeTrueColumn U S e he B hp k
      ((actualJointSpectrum U S e he hp).resolution.band k v) =
      (nativeActualLimitBlocks U S e he B).out (k+2)
        ((actualJointSpectrum U S e he hp).resolution.band k v) := by
  unfold nativeTrueColumn
  rw [ContinuousLinearMap.mul_apply,(actualJointSpectrum U S e he hp).resolution.diagonal,if_pos rfl]

theorem nativeRapidField_band_value
    (hsize : ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ k,
      ‖nativeTrueColumn U S e he B hp k‖ ≤ C*(1+(k:ℝ))^m)
    (hrapid : ∀ p : ℕ, ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ (j k : ℕ) (v : Hilbert U S e he),
      (1+(j:ℝ))^p * ‖(actualJointSpectrum U S e he hp).resolution.band j
        (nativeTrueColumn U S e he B hp k v)‖ ≤ C*(1+(k:ℝ))^m*‖v‖)
    (k : ℕ) (v : Hilbert U S e he) :
    (nativeRapidField U S e he B hp hsize hrapid).value
      (actualJointSpectrum U S e he hp).resolution
      ⟨(actualJointSpectrum U S e he hp).resolution.band k v,
        (actualJointSpectrum U S e he hp).resolution.band_smooth k v⟩ =
      (nativeActualLimitBlocks U S e he B).out (k+2)
        ((actualJointSpectrum U S e he hp).resolution.band k v) := by
  rw [ActualRapidBandMap.value_on_band]
  exact nativeTrueColumn_band U S e he B hp k v

end ActualUltraPreHilbert
#print axioms XuGap.ActualUltraPreHilbert.nativeTrueColumn_band
#print axioms XuGap.ActualUltraPreHilbert.nativeRapidField_band_value
end XuGap
