import ActualPortAuxPastScalarFace432
/-! Exact closed-past plaquette product on the same raw doubled
native links, including arbitrary half local face factors.
This proves locality for a scalar candidate, not the whole
reflection split or equality of auxiliary scalar laws. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}
def actualPortAuxPastFace432(p:Face (ZMod (N*2:Side).val)):Prop:=
    N.val≤(p.1 3).val∨((p.1 3).val=0 ∧ p.2.val.1≠3 ∧ p.2.val.2≠3)
def actualPortAuxPastFaceFactor432(F:Face (ZMod (N*2:Side).val)→SU.group.El→ℂ)
    (U:Bkg (N*2)):ℂ:=
  ∏p ∈ (Finset.univ.filter actualPortAuxPastFace432),F p (faceValue U p)
theorem actualPortAuxPastFaceValueLocal432(U V:Bkg (N*2))
    (h:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e)
    (p:Face (ZMod (N*2:Side).val))(hp:actualPortAuxPastFace432 p):
    faceValue U p=faceValue V p:=by
  let x:=p.1
  let i:=p.2.val.1
  let j:=p.2.val.2
  have hij:i≠j:=p.2.property.ne
  obtain ⟨hi,hij',hj,hji⟩:=actualPortAuxPastRawSquareReads432 x i j hij hp
  unfold faceValue
  change travel U x (square i j)=travel V x (square i j)
  simp only [square,travel,Step.pos_read,Step.neg_read,Step.vec_pos,Step.vec_neg,mul_one]
  rw [show x+step i+step j-step i=x+step j by abel,
    show x+step i+step j+(-step i)-step j=x by abel]
  rw [h _ hi,h _ hij',h _ hji,h _ hj]
theorem actualPortAuxPastFaceFactorLocal432(F:Face (ZMod (N*2:Side).val)→SU.group.El→ℂ)
    (U V:Bkg (N*2))(h:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e):
    actualPortAuxPastFaceFactor432 F U=actualPortAuxPastFaceFactor432 F V:=by
  unfold actualPortAuxPastFaceFactor432
  apply Finset.prod_congr rfl
  intro p hp
  rw [actualPortAuxPastFaceValueLocal432 U V h p (Finset.mem_filter.mp hp).2]
end
end Paper
#print axioms Paper.actualPortAuxPastFaceValueLocal432
#print axioms Paper.actualPortAuxPastFaceFactorLocal432
