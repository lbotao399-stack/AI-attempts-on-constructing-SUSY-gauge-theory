import B7ActualPortNativeMarkedSparRank432
import YM.CF.Index.Split

/-! Native exact index trace/topological charge readout on the actual
marked first-male projector. This is a finite identity, not a mod-four
or equal-rank assertion. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Index.Section Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPortNativeFrameIndexTrace432 {I:Type*}[Fintype I][DecidableEq I][Nonempty I]
    (W:WilsonFrame I)(h:Safe W.H):
    (W.chir*(1-W.overlap)).trace=(W.plus.rank:ℂ)-((projector W.H).rank:ℂ):=by
  have he:W.chir*(1-W.overlap)=W.plus-projector W.H:=by
    unfold WilsonFrame.overlap WilsonFrame.plus projector
    rw [mul_sub,mul_one,Algebra.mul_smul_comm,mul_add,mul_one,←mul_assoc W.chir W.chir,W.chirSq,one_mul]
    module
  rw [he,Matrix.trace_sub,trace_rank (show IsIdempotentElem W.plus from W.plusSq),trace_rank h.projection.isIdempotentElem]

theorem actualPortNativeSpinAdd432 (N:Side)(A A':Op SpinIdx):
    spin N YM.CF.SU.Slot (A+A')=spin N YM.CF.SU.Slot A+spin N YM.CF.SU.Slot A':=by
  unfold spin
  rw [←jump_add]
  congr 1
  funext x
  ext x y
  simp [add_mul]

theorem actualPortNativeSpinScalar432 (N:Side)(A:Op SpinIdx)(c:ℂ):
    spin N YM.CF.SU.Slot (c • A)=c • spin N YM.CF.SU.Slot A:=by
  unfold spin
  rw [←jump_smul]
  congr 1
  funext x
  ext p q
  simp [mul_assoc]

theorem actualPortNativeUpperPlus432 {N:Side}(W:Bkg N)(d:Site N):
    (frame matter W d).plus=cutM (upperP N):=by
  rw [plane_diag,raising,actualPortNativeSpinScalar432,actualPortNativeSpinAdd432,spin_one]
  unfold WilsonFrame.plus
  change (1/2:ℝ) • (1+spin N YM.CF.SU.Slot grading)=(1/2:ℂ) • (1+spin N YM.CF.SU.Slot grading)
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
  rfl

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}
theorem actualPortNativeMarkedIndexTrace432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(d:Site (CSide m B)):
    ((frame matter (links U) d).chir*(1-(frame matter (links U) d).overlap)).trace=
      ((tickA (CSide m B)).rank:ℂ)-((spar j firstM U).rank:ℂ):=by
  rw [actualPortNativeFrameIndexTrace432 _ (band matter (links U) d (plaq_lens P.baseY hU)),actualPortNativeUpperPlus432,←actualPortNativeMarkedSparRank432 P k U hU d]
  unfold tickA portW
  rw [Matrix.rank_submatrix]
end
end Paper
#print axioms Paper.actualPortNativeFrameIndexTrace432
#print axioms Paper.actualPortNativeMarkedIndexTrace432
