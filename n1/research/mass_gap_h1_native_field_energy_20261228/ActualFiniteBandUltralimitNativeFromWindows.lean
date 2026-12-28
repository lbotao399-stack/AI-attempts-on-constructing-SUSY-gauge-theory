import XuGap.ActualFiniteBandUltralimitNativeTrueRow
import XuGap.ActualRapidBandMapOfRows
import XuGap.EnergyBlocks
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e) (hp : ∀ n, 0 < e n)
theorem nativeTrueColumn_rapidRows (m : ℕ)
    (h : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^m/(1+|(j:ℝ)-k|)^N) (p : ℕ) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ (j k : ℕ) (v : Hilbert U S e he),
      (1+(j:ℝ))^p * ‖(actualJointSpectrum U S e he hp).resolution.band j
      (nativeTrueColumn U S e he B hp k v)‖ ≤ C*(1+(k:ℝ))^d*‖v‖ := by
  obtain ⟨C,hC,h⟩ := h (p+m+2)
  refine ⟨2^(p+m)*C,p+m,by positivity,fun j k v => ?_⟩
  have hR := nativeTrueRow_cost U S e he B hp j k _ (h j k)
  have hV := ((actualJointSpectrum U S e he hp).resolution.band j *
    nativeTrueColumn U S e he B hp k).le_of_opNorm_le hR v
  change ‖(actualJointSpectrum U S e he hp).resolution.band j
      (nativeTrueColumn U S e he B hp k v)‖ ≤ _ at hV
  refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (1+(j:ℝ))^p)).trans ?_
  have ht := mul_le_mul_of_nonneg_right (unit_energy_weight p m j k) (by positivity : 0 ≤ C*‖v‖)
  convert ht using 1 <;> ring

def nativeActualRapidMapFromWindows (m : ℕ)
    (h : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^m/(1+|(j:ℝ)-k|)^N) :
    ActualRapidBandMap (actualJointSpectrum U S e he hp).resolution :=
  actualRapidBandMapOfRows _ (nativeTrueColumn U S e he B hp)
    (nativeTrueColumn_rapidRows U S e he B hp m h)


#print axioms XuGap.ActualUltraPreHilbert.nativeTrueColumn_rapidRows
#print axioms XuGap.ActualUltraPreHilbert.nativeActualRapidMapFromWindows
end ActualUltraPreHilbert
end XuGap
