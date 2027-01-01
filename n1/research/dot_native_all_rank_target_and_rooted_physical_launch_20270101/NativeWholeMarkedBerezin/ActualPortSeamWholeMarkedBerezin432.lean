import ActualPortSeamGaussian432
import ActualPortSeamMarkedFields432

/-! Exact sign on the original entire marked insertion across the AP
seam, under the stated physical parity-preserving Z. The same arbitrary
fine gauge field is used in both marked words. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 900000

theorem actualPortSeamWholeMarkedBerezin432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    {K:Type*}[Group K](R:K→*UNI (Fin 3))(W:RLink N K)
    (V:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (C:Op SpinIdx)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (d:Site N)(w:List (Site N×ActualPortFieldLight432))
    (h:Safe (frame R W (anticut N)).H):
    (w.map fun e=>actualPortSeamFieldSign432 d e.1 e.2).prod *
      actualPortBerezinLight432
        (actualPortGrassGaussian432 (spin N (Fin 3) C*(frame R W d).overlap)*
          actualPortNativeWord432 V Z w)=
      actualPortBerezinLight432
        (actualPortGrassGaussian432 (spin N (Fin 3) C*(frame R W (anticut N)).overlap)*
          actualPortNativeWord432 V Z w) := by
  have he:=actualPortSeamChargedBerezin432 d R W C h (actualPortNativeWord432 V Z w)
  rw [actualPortSeamWholeMarkedWord432 V Z hZ d w,mul_smul_comm,map_smul,smul_eq_mul] at he
  exact he

end
end Paper
#print axioms Paper.actualPortSeamWholeMarkedBerezin432
