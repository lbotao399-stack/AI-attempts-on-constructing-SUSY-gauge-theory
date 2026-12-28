import NativeSign
import XuGap.ActualNativeQuaternionicGraph

/-!
# Charge conjugation for the sign and the occupied graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift torusWeight torusWeight_ge)
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignSize
variable {n : ℕ} [NeZero n] {δ : ℝ} {A : Config n}
open XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeSpectralReality
open XuGap.ActualMagneticGraphProjector
variable {M N : Matrix (FullIndex n) (FullIndex n) ℂ}

open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeQuaternionicGraph

def nativeReal (M : Matrix (FullIndex n) (FullIndex n) ℂ) : Prop := jReal (jMatrix n) M

theorem nativeReal.graph (a : nativeReal M) (b : nativeReal N) :
    nativeReal (M + graphC M N) :=
  jReal_add (jMatrix n) _ _ a (graphC_jReal (jMatrix n) _ _ a b)

theorem sign_real (d : 0 ≤ δ) (h : loops A δ) (q : loss δ < 1) (k : ℕ) :
    nativeReal (actualT k A) :=
  spectral_sign_reality _ _ (sign_hermitian k A)
    (actualSignMatrix_J n k (nativeU A) (nativeU_real A) (native_norm A))
    _ (loss_nonneg d) q (source_defect d h k)

theorem occupied_real (d : 0 ≤ δ) (h : loops A δ) (q : loss δ < 1) (k : ℕ) :
    nativeReal (occupiedNative k A) :=
  jReal_sub (jMatrix n) _ _ (jReal_one (jMatrix n))
    (positiveProjection_jReal (jMatrix n) _ (sign_hermitian k A) (sign_real d h q k))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.nativeReal.graph
#print axioms XuGap.MagneticGrid.sign_real
#print axioms XuGap.MagneticGrid.occupied_real
