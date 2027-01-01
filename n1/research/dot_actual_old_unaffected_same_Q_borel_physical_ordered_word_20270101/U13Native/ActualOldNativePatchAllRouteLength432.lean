import ActualOrderedLiftRouteCore432

/-! Path length of the original ordered lifted patch routes, without
any shortening on the torus. A complete lifted site roster in the
physical rectangle |z_i|≤P yields uniform K≥8P for every
actual pair and rooted route. The complete patch-roster bound
must be supplied for all I, not inferred from offset members alone. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem actualOldNativeOrderedLiftLength432 (o:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute o z).length=∑i,(z i).natAbs:=by
  calc
    _=∑i:Fin 4,(z (o i)).natAbs:=by
      simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,Nat.add_assoc]
    _=_:=Equiv.sum_comp o (fun i=>(z i).natAbs)

theorem actualOldNativePatchAllRouteLength432 {I:Type}(lift:I→LiftVector)
    (P K:ℕ)(hK:8*P≤K)(hLift:∀u j,(lift u j).natAbs≤P):
    (∀u,(canonicalRoute (lift u)).length≤K) ∧
    (∀u v o,(actualOrderedLiftRoute o (lift v-lift u)).length≤K) ∧
    (∀u o,(actualOrderedLiftRoute o (lift u)).length≤K):=by
  have hRoot:∀u:I,∑j:Fin 4,(lift u j).natAbs≤K:=by
    intro u
    calc
      _≤∑j:Fin 4,P:=Finset.sum_le_sum (fun j _=>hLift u j)
      _≤K:=by simp <;> omega
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [canonicalRoute_length]
    exact hRoot u
  · intro u v o
    rw [actualOldNativeOrderedLiftLength432]
    calc
      _≤∑j:Fin 4,2*P:=Finset.sum_le_sum (fun j _=>by
        change (lift v j-lift u j).natAbs≤2*P
        have hv:=(hLift v j)
        have hu:=(hLift u j)
        omega)
      _≤K:=by simp <;> omega
  · intro u o
    rw [actualOldNativeOrderedLiftLength432]
    exact hRoot u

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePatchAllRouteLength432
