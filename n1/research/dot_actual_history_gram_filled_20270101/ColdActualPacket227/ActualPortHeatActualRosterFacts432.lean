import ActualPortHeatActualPairedCFC432
import ActualPortHeatPairProjectionOrthogonal432
/-! The genuine quaternionic Hermitian paired list is converted to
the exact native matrix pair roster. All projectors, cross products
and pair phases are derived from actual list membership, not an
independent chosen matrix table. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
def actualPortHeatActualPair432(p:ActualPortLabeledEigenPair432 n):ActualPortHeatPair432 n:=
  (fun i=>p.2.1 i,fun i=>p.2.2 i)
theorem actualPortHeatActualRosterFacts432(H J:Op n)(hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)
    (L:List (ActualPortLabeledEigenPair432 n))
    (hL:∀p∈L,p.2.1∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
      p.2.2∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
      p.2.2= -actualPortPairEucAnti432 J p.2.1 ∧
      ⟪p.2.1,p.2.1⟫_ℂ=1 ∧ ⟪p.2.2,p.2.2⟫_ℂ=1 ∧ ⟪p.2.1,p.2.2⟫_ℂ=0)
    (hCross:L.Pairwise actualPortEigenPairCross432):
    let R:=L.map actualPortHeatActualPair432
    (∀p∈R,p.2= -actualPortPairConjVector432 J p.1)∧
    (∀p∈R,IsStarProjection (actualPortHeatPairP432 p) ∧ trace (actualPortHeatPairP432 p)=2 ∧
      actualPortHeatPairP432 p*J=J*cc (actualPortHeatPairP432 p))∧
    R.Pairwise (fun p q=>actualPortHeatPairP432 p*actualPortHeatPairP432 q=0):=by
  intro R
  have hp:∀p∈R,p.2= -actualPortPairConjVector432 J p.1:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    ext i
    have h:=congrArg (fun x:ActualPortPairEuc432 n=>x i) (hL q hq).2.2.1
    simpa [actualPortHeatActualPair432,actualPortPairEucAntiAt432,PiLp.neg_apply,Pi.neg_apply] using h
  refine ⟨hp,?_,?_⟩
  · intro p hP
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hP
    let u:n→ℂ:=fun i=>q.2.1 i
    let v:n→ℂ:=fun i=>q.2.2 i
    have hu:dotProduct (fun i=>star (u i)) u=1:=by rw [actualPortHeatPairInnerDot432];exact (hL q hq).2.2.2.1
    have hv:dotProduct (fun i=>star (v i)) v=1:=by rw [actualPortHeatPairInnerDot432];exact (hL q hq).2.2.2.2.1
    have huv:dotProduct (fun i=>star (u i)) v=0:=by rw [actualPortHeatPairInnerDot432];exact (hL q hq).2.2.2.2.2
    have hvu:dotProduct (fun i=>star (v i)) u=0:=by
      rw [actualPortHeatPairInnerDot432,←inner_conj_symm,(hL q hq).2.2.2.2.2]; simp
    exact ⟨actualPortHeatPairProjectionIdempotent432 u v hu hv huv hvu,
      actualPortHeatPairProjectionTrace432 u v hu hv,
      actualPortHeatPairProjectionIntertwine432 J hr hsk hJ u v (hp _ hP)⟩
  · unfold R
    rw [List.pairwise_map]
    apply hCross.imp
    intro p q h
    apply actualPortHeatPairProjectionOrthogonal432
    · change dotProduct (fun i=>star (p.2.1 i)) (fun i=>q.2.1 i)=0
      rw [actualPortHeatPairInnerDot432];exact h.1
    · change dotProduct (fun i=>star (p.2.1 i)) (fun i=>q.2.2 i)=0
      rw [actualPortHeatPairInnerDot432];exact h.2.1
    · change dotProduct (fun i=>star (p.2.2 i)) (fun i=>q.2.1 i)=0
      rw [actualPortHeatPairInnerDot432];exact h.2.2.1
    · change dotProduct (fun i=>star (p.2.2 i)) (fun i=>q.2.2 i)=0
      rw [actualPortHeatPairInnerDot432];exact h.2.2.2
end
end Paper
#print axioms Paper.actualPortHeatActualRosterFacts432
