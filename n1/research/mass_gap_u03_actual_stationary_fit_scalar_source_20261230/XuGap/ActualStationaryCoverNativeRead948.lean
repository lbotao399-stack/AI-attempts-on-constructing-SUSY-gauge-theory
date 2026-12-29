import XuGap.ActualStationaryCoverSignSource948
import XuGap.ActualStationaryCoverCharacterAlgebra948

/-! Register each character read with the actual same original
native held gauge sign matrix (all 24 transported order words).
No independent sign/phase matrix is supplied. -/
noncomputable section
namespace XuGap.ActualStationaryCoverNativeRead948
open scoped BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualMagneticTransportedConvolution
open XuGap.ActualStationaryCoverSignSource948 XuGap.ActualStationaryCoverTransportSource948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericCharacter948
open XuGap.ActualStationaryDeckCharacter948 XuGap.ActualStationaryDeckCharacterPath948
variable {n:ℕ} [NeZero n]

theorem actual_char_read (q:Fin 4→ℂ) (hq:∀i,‖q i‖=1)
    (k:ℕ) (A:Config n) (x y:Site n):
    period (torusShift n) (actPhase (phase q) (coverSign k A)) x y=
      physicalSignKernel n k (charU q (nativeU A)) x y:=by
  have h0:∀i,q i≠0:=fun i=>norm_ne_zero_iff.mp (by rw [hq];norm_num)
  unfold period actPhase coverSign ActualStationaryCoverTransportSource948.transported physicalSignKernel transportedKernel
  apply tsum_congr
  intro r
  rw [char_physical_order q h0,mul_smul_comm]

theorem actual_char_flatten (q:Fin 4→ℂ) (hq:∀i,‖q i‖=1)
    (k:ℕ) (A:Config n):
    flatten (period (torusShift n) (actPhase (phase q) (coverSign k A)))=
      actualSignMatrix n k (charU q (nativeU A)):=by
  have he:period (torusShift n) (actPhase (phase q) (coverSign k A))=
      physicalSignKernel n k (charU q (nativeU A)):=funext fun x=>funext fun y=>actual_char_read q hq k A x y
  rw [he]
  rfl

end XuGap.ActualStationaryCoverNativeRead948
end
#print axioms XuGap.ActualStationaryCoverNativeRead948.actual_char_read
#print axioms XuGap.ActualStationaryCoverNativeRead948.actual_char_flatten
