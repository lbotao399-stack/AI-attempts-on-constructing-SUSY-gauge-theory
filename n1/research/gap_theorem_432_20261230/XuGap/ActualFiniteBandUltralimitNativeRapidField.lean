import XuGap.ActualFiniteBandUltralimitJointSpectrum
import XuGap.ActualFiniteBandUltralimitNativeField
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

end ActualUltraPreHilbert

end XuGap
