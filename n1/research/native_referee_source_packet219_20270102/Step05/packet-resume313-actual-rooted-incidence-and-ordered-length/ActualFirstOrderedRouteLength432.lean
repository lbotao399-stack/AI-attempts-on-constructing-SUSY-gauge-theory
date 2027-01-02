import ActualOrderedLiftRouteCore432

/-! Literal original all24 ordered path length equals integer l1
norm, independent of permutation and physical period. Retains the
signed length and does not shorten periodic routes. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

theorem actualOrderedLiftLength (σ:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute σ z).length=∑i:Fin 4,(z i).natAbs:=by
  calc
    _=∑i:Fin 4,(z (σ i)).natAbs:=by
      simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,Nat.add_assoc]
    _=_:=Equiv.sum_comp σ (fun i:Fin 4=>(z i).natAbs)

theorem actualFirstOrderedPairLength432(σ:FrameOrder)(z w:LiftVector)(P:ℕ)
    (hz:∀i,|z i|≤(P:ℤ))(hw:∀i,|w i|≤(P:ℤ)):
    (actualOrderedLiftRoute σ (z-w)).length≤8*P:=by
  rw [actualOrderedLiftLength]
  calc
    _≤∑i:Fin 4,2*P:=by
      apply Finset.sum_le_sum
      intro i _
      have h:|z i-w i|≤2*(P:ℤ):=(abs_sub _ _).trans (by linarith [hz i,hw i])
      rw [←Int.natCast_natAbs] at h
      change (z i-w i).natAbs≤2*P
      exact_mod_cast h
    _=_:=by simp;omega

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrderedLiftLength
#print axioms Step17Source.Occupied.HardTwo.actualFirstOrderedPairLength432
