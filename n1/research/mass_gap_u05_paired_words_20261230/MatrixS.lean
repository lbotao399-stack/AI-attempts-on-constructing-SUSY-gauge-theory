import PairedWords.Spinor

/-! Conjugate coefficients and the actual charge times normal Dirac matrix. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}

def signedS (a : Fin 4) : SpinM := -(chargeSpin * gammaSpin a)

theorem spin_reflection (a : Fin 4) : signedS a = spinJ * rotateSpin a := by
  simp only [signedS,chargeSpin,neg_mul,neg_neg,Matrix.mul_assoc,grading_gamma,rotateSpin]

theorem spin_entry (a i j : Fin 4) :
    signedS a i j = if j = target a i then factorS a i else 0 := by
  have p : rotateSpin a (partner i) j = -conj (rotateSpin a j (partner i)) := by
    have e : conj (rotateSpin a j (partner i)) = -rotateSpin a (partner i) j :=
      congrFun (congrFun (rotate_star a) (partner i)) j
    rw [e,neg_neg]
  rw [spin_reflection,Matrix.mul_apply]
  simp only [spinJ_entry,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [p,rotate_monomial,target,factorS]
  split <;> simp

#print axioms PairedWords.signedS
#print axioms PairedWords.spin_reflection
#print axioms PairedWords.spin_entry

end PairedWords
end
