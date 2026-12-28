import XuGap.ActualFiniteBandUltralimitActualCuts
import XuGap.SpectralBands

/-! Actual unit spectral bands inside the adjacent auxiliary window.
The lower endpoint is excluded for j>0; no equality of sharp
cuts at atoms. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
theorem actualJointSpectrum_band_upper (hp : ∀ n, 0 < e n) (j : ℕ) :
    scaledCut U S e he (j+2) (by positivity) *
      (actualJointSpectrum U S e he hp).resolution.band j =
        (actualJointSpectrum U S e he hp).resolution.band j := by
  let T := actualJointSpectrum U S e he hp
  have hP : scaledCut U S e he (j+2) (by positivity) * T.cut ((j:ℝ)+1) =
      T.cut ((j:ℝ)+1) := by
    simpa only [show ((j:ℝ)+1)+1=(j:ℝ)+2 by ring] using
      actualAuxCut_right_sandwich U S e he T (actualJointSpectrum_continuous U S e he hp)
      ((j:ℝ)+1) 1 (by positivity) (by norm_num) hp
  have hb : T.cut ((j:ℝ)+1) * T.resolution.band j = T.resolution.band j := by
    change T.read (energySymbol ((j:ℝ)+1))*T.read (sliceSymbol j) = _
    rw [← T.mul (energySymbol_bounded _) (slice_bounded j)]
    change T.read (fun p => energySymbol ((j:ℝ)+1) p*sliceSymbol j p) = T.read (sliceSymbol j)
    congr 1
    funext p
    by_cases h : p.1 ≤ (j:ℝ)+1 <;> simp [sliceSymbol,energySymbol,h]
  rw [← hb,← mul_assoc,hP]

theorem actualJointSpectrum_band_lower (hp : ∀ n, 0 < e n) (j : ℕ) (hj : 0 < j) :
    scaledCut U S e he j (Nat.cast_nonneg j) * (actualJointSpectrum U S e he hp).resolution.band j = 0 := by
  let T := actualJointSpectrum U S e he hp
  have hP : scaledCut U S e he j (Nat.cast_nonneg j) * T.cut j =
      scaledCut U S e he j (Nat.cast_nonneg j) :=
    (actualAuxCut_sandwich_reverse U S e he T (actualJointSpectrum_continuous U S e he hp)
      j 1 (Nat.cast_nonneg j) (by norm_num) hp).1
  have hb : T.cut j * T.resolution.band j = 0 := by
    change T.read (energySymbol j)*T.read (sliceSymbol j) = 0
    rw [← T.mul (energySymbol_bounded _) (slice_bounded j)]
    have hEq : (fun p => energySymbol j p*sliceSymbol j p) = fun _ => (0:ℂ) := by
      funext p
      by_cases h : p.1 ≤ (j:ℝ)
      · simp [energySymbol,sliceSymbol,h,Nat.ne_of_gt hj,not_lt_of_ge h]
      · simp [energySymbol,sliceSymbol,h]
    rw [hEq,T.zero]
  rw [← hP,mul_assoc,hb,mul_zero]


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum_band_upper
#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum_band_lower
end XuGap
