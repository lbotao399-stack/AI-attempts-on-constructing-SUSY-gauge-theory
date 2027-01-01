import B7ActualPortNativeMarkedIndexTrace432
import ActualPortMatterSlotFrameReindex432

/-! Exact native marked raw charge through the same actual finite
matter slot reindex and literal real-Pauli color unitary. The target
light chirality and overlap are the original exact transformed kernels. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 900000

theorem actualPortIndexReindexTrace432 {m n:Type*}[Fintype m][Fintype n][DecidableEq m][DecidableEq n]
    (e:m≃n)(A:Op n):(actualIndexReindex432 e A).trace=A.trace:=by
  change (∑i:m,A (e i) (e i))=∑i:n,A i i
  exact Equiv.sum_comp e (fun i=>A i i)

theorem actualPortNativeRealIndexTrace432 {N:Side}(W:Bkg N)(d:Site N)(hs:Safe (frame matter W d).H):
    ((frame actualPortRealColorHom432 W d).chir*(1-(frame actualPortRealColorHom432 W d).overlap)).trace=
      ((frame matter W d).chir*(1-(frame matter W d).overlap)).trace:=by
  have h:twist (actualPortColorChange432 N actualPortColorPauliUnitary432)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
        ((frame matter W d).chir*(1-(frame matter W d).overlap)))=
      (frame actualPortRealColorHom432 W d).chir*(1-(frame actualPortRealColorHom432 W d).overlap):=by
    simp only [map_mul,map_sub,map_one]
    change twist (actualPortColorChange432 N actualPortColorPauliUnitary432)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (spin N YM.CF.SU.Slot grading))*_=_
    rw [actualPortMatterSpinReindex432,actualPortColorChangeSpin432,actualPortMatterRealOverlap432 W d hs]
    rfl
  have ht:=congrArg Matrix.trace h
  rw [trace_twist,actualPortIndexReindexTrace432] at ht
  exact ht.symm

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}
theorem actualPortNativeMarkedRealIndexTrace432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(d:Site (CSide m B)):
    ((frame actualPortRealColorHom432 (links U) d).chir*(1-(frame actualPortRealColorHom432 (links U) d).overlap)).trace=
      ((tickA (CSide m B)).rank:ℂ)-((spar j firstM U).rank:ℂ):=by
  rw [actualPortNativeRealIndexTrace432 _ _ (band matter (links U) d (plaq_lens P.baseY hU)),actualPortNativeMarkedIndexTrace432 P k U hU d]
end
end Paper
#print axioms Paper.actualPortNativeRealIndexTrace432
#print axioms Paper.actualPortNativeMarkedRealIndexTrace432
