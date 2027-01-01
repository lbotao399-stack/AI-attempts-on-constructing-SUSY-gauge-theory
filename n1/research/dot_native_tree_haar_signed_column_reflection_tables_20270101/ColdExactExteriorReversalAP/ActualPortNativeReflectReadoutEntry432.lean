import ActualPortOriginalNativeFourierReflect432
/-! Exact physical reflection matrix entry, including the original
single AP winding sign. This is stronger than prior partner support. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix Kronecker
noncomputable section
set_option maxHeartbeats 500000

theorem actualPortNativeReflectReadoutEntry432(N:Side)(a:Axis)(i j:Single N):
    (YM.CF.Fixed.reflectP N a).val j i=
      if YM.CF.Fixed.partnerSite N a j.1.1=i.1.1 then
        -(YM.CF.Mir.pin a j.1.2 i.1.2 * (1:Op Slot) j.2 i.2) else 0:=by
  rw [YM.CF.Fixed.reflect_readout,loveAt]
  simp [unityP,Matrix.submatrix_apply,jump_apply,Matrix.kronecker_apply,helix]
end
end Paper
#print axioms Paper.actualPortNativeReflectReadoutEntry432
