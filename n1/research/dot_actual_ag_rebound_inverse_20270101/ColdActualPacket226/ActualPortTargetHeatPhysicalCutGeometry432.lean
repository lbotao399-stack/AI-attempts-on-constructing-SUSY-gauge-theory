import ActualPortTargetHeatPhysicalCutCore432
/-! The literal physical spin cut is the target grading, and the
actual real spinJ pairs preserve that cut.  Supplies lower Fourier support, separate from fixed reference Pf norm. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
def actualPortTargetLowerCut432(N:Side):Finset (Tx N (Fin 3)):=
  actualPortTargetLowerCutCore432 N
theorem actualPortTargetPhysicalCutGrading432(N:Side):
    let B:=cutM (actualPortTargetLowerCut432 N)ᶜ
    B-(1-B)=spin N (Fin 3) grading:=actualPortTargetPhysicalCutGradingCore432 N
theorem actualPortTargetPhysicalSpinJCross432(N:Side)(i j:Tx N (Fin 3))
    (h:¬(i∈actualPortTargetLowerCut432 N↔j∈actualPortTargetLowerCut432 N)):
    (spin N (Fin 3) spinJ) i j=0:=
  actualPortTargetPhysicalSpinJCrossCore432 N i j h
theorem actualPortTargetPhysicalCutCommute432(N:Side):
    Commute (cutM (actualPortTargetLowerCut432 N)ᶜ) (spin N (Fin 3) spinJ):=
  actualPortTargetPhysicalCutCommuteCore432 N

theorem actualPortTargetPhysicalSpinJUnit432(N:Side):
    let J:=spin N (Fin 3) spinJ
    J*star J=1∧star J*J=1:=by
  intro J
  obtain ⟨hr,hsk,hJ⟩:=actualPortTargetSpinJRealityOnly432 N
  have hs:star J= -J:=by
    have h:star J=(cc J)ᵀ:=by ext i j;rfl
    rw [h,hr,hsk]
  constructor
  · rw [hs,mul_neg,hJ,neg_neg]
  · rw [hs,neg_mul,hJ,neg_neg]
theorem actualPortTargetPhysicalCutSupport432(N:Side)(i j:Tx N (Fin 3))
    (hj:j∉actualPortTargetLowerCut432 N):
    (spin N (Fin 3) spinJ*cutM (actualPortTargetLowerCut432 N)) i j=0:=by
  simp [cutM,Matrix.mul_diagonal, hj]
end
end Paper
#print axioms Paper.actualPortTargetPhysicalCutGrading432
#print axioms Paper.actualPortTargetPhysicalCutCommute432
#print axioms Paper.actualPortTargetPhysicalSpinJUnit432
