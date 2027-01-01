import ActualOldNativePhysicalPauliCurvatureJet432
import ActualOldNativePhysicalPauliAdjointField432
import ActualOldNativeSignedAffineCoordinates432
/-! Exact original signed physical column under the genuine constant
Pauli gauge, including negative stored predecessor and inverse
adjoint. No color summand discarded. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "s" => actualOldNativePhysicalPauliSign432
def actualOldNativePhysicalPauliField432(a:Fin 3)(U:Config n):Config n:=
  actualOldJetGaugeField432 (fun _=>actualOldNativePhysicalPauliHalfTurn432 a) U
theorem actualOldNativePhysicalPauliFieldInv432(a:Fin 3)(U:Config n)(e:Link n):
    (actualOldNativePhysicalPauliField432 a U e)⁻¹=
      actualOldNativePhysicalPauliHalfTurn432 a*(U e)⁻¹*(actualOldNativePhysicalPauliHalfTurn432 a)⁻¹:=by
  simp [actualOldNativePhysicalPauliField432,actualOldJetGaugeField432,mul_assoc]
theorem actualOldNativePhysicalPauliSignedField432(a:Fin 3)(U:Config n)(h:ActualOldNativeAffineChannel432):
    actualOldNativeAffineSignedField432 (actualOldNativePhysicalPauliField432 a U) h=
      actualOldNativePhysicalPauliField432 a (actualOldNativeAffineSignedField432 U h):=by
  funext e
  unfold actualOldNativeAffineSignedField432
  by_cases he:h.2 e.2=true
  · simp [he,actualOldNativePhysicalPauliField432,actualOldJetGaugeField432]
  · simp [he,actualOldNativePhysicalPauliFieldInv432,actualOldNativePhysicalPauliField432,actualOldJetGaugeField432,mul_assoc]
theorem actualOldNativePhysicalPauliReplica432(a:Fin 3)(L:ℕ)(V:Config m):
    centeredReplica (n:=n) L (actualOldNativePhysicalPauliField432 a V)=
      actualOldNativePhysicalPauliField432 a (centeredReplica (n:=n) L V):=by
  funext e
  unfold centeredReplica actualOldNativePhysicalPauliField432 actualOldJetGaugeField432
  split <;> simp [*]
theorem actualOldNativePhysicalPauliSignedColumn432(a c:Fin 3)(U:Config n)
    (h:ActualOldNativeAffineChannel432)(D D':(Link n×Fin 3)→ℝ)
    (hD:∀q,D' q=s a c*s a q.2*D q)(q:Link n×Fin 3):
    actualOldNativeAffinePhysicalColumn432 (actualOldNativePhysicalPauliField432 a U) h D' q=
      s a c*s a q.2*actualOldNativeAffinePhysicalColumn432 U h D q:=by
  unfold actualOldNativeAffinePhysicalColumn432
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hD]
  split
  · rename_i he
    simp only [he,if_true]
    by_cases hd:d=q.2
    · subst d; simp
    · simp [hd]
  · rename_i he
    simp only [he,if_false]
    rw [actualOldNativePhysicalPauliFieldInv432,actualOldNativePhysicalPauliAdjointConj432]
    calc
      _=(s a d*s a d)*((s a c*s a q.2)*(-adjColor ((U q.1)⁻¹) d q.2*D (actualOldNativeAffineSignedStoredInv432 h q.1,d))):=by ring
      _=_:=by rw [actualOldNativePhysicalPauliSignSq432,one_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliSignedField432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliReplica432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliSignedColumn432
