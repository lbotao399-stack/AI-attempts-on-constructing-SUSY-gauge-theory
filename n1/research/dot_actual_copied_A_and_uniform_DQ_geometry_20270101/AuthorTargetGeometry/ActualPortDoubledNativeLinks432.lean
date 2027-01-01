import ActualPortSU2MatrixGroup432
import ActualPortDoubledNativeNode432
import YM.Wilson.Law

/-! Exact same doubled physical two-link reads and defining SU(2)
matrices between the author port and the literal target formula.
No different native one-grid gauge law is used. -/
namespace Paper
open YM YM.Lattice
noncomputable section
abbrev TargetNativeGaugeField (N:ℕ+):=Site N×Fin 4→TargetMatrixSU2
def actualPortNativeGaugeField432 {N:ℕ+}(U:YM.Wilson.Config YM.CF.SU.group N):TargetNativeGaugeField N:=
  fun e=>actualPortSU2MatrixEquiv432 (U e)

def actualPortTargetFineLink432 {N:ℕ+}(U:TargetNativeGaugeField (N*2)):TargetNativeGaugeField N:=
  fun e=>let x:Site (N*2):=fun i=>((2*(e.1 i).val+1:ℕ):ZMod (N*2:ℕ+).val)
    U (x,e.2)*U (x+Pi.single e.2 1,e.2)

theorem actualPortDoubledNativeLinks432 {N:ℕ+}
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N)):
    actualPortNativeGaugeField432 (YM.CF.Cube.links U)=
      actualPortTargetFineLink432 (actualPortNativeGaugeField432 U):=by
  funext e
  rcases e with ⟨x,i⟩
  unfold actualPortNativeGaugeField432 YM.CF.Cube.links actualPortTargetFineLink432
  rw [map_mul,actualPortDoubledNativeNode432]
  rfl
end
end Paper
#print axioms Paper.actualPortDoubledNativeLinks432
