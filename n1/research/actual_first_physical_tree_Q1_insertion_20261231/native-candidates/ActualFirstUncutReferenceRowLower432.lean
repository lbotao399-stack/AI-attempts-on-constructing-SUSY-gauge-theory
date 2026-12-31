import ActualFirstStationaryUncutWilsonJet432

/-! Actual first full physical row lower bound: complete fine Wilson
K1 energy and ONLY the true reference signed soft noise channel.
No c_d or channel count multiplying the Wilson piece, and no window
covariance. Local geometric tree gap supplies the remaining
cochain estimate separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstStationaryReferenceChannel432:ActualOrdinaryStationaryChannel:=
  (Equiv.refl (Fin 4),fun _=>true)

/-- On the true reference orientation the actual signed pullback is
identity, at any actual centered origin. -/
theorem actualFirstStationarySignedReference432 (c:Paper.Lattice N)
    (A:FirstStationaryPotential N):
    actualOrdinarySignedPotential c actualFirstStationaryReferenceChannel432 A=A:=by
  funext e
  have h:actualOrdinarySignedSite c actualFirstStationaryReferenceChannel432 e.1.1=e.1.1:=by
    funext j
    simp [actualOrdinarySignedSite,actualFirstStationaryReferenceChannel432]
  unfold actualOrdinarySignedPotential
  rw [h]
  rfl

/-- No extra cd factor: the full fine Wilson match already paid the
actual canonical top cubic. Taking one real reference channel in
the nonnegative physical row squares loses exactly κ/384. -/
theorem actualFirstUncutReferenceRowLower432
    (step:ActualOrdinaryHistoryStep)(hκ:0≤step.κ)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2)):
    (∑ p:Paper.Lattice (N*2)×HistTwo×Fin 3,(actualOrdinaryStationaryF1 A p)^2)+
      (step.κ/384)*(∑ e:(Paper.Lattice M×Fin 4)×Fin 3,
        (actualFirstHardSoftQ1_432 step data cutF actualFirstStationaryReferenceChannel432 A e)^2)
      ≤∑ i:ActualFirstUncutStationaryRow432 N M,
        (actualFirstUncutE1_432 step data cutF A 0 i)^2:=by
  classical
  let Q:=actualFirstHardSoftQ1_432 step data cutF actualFirstStationaryReferenceChannel432 A
  have hp:∀e:(Paper.Lattice M×Fin 4)×Fin 3,
      (actualFirstUncutE1_432 step data cutF A 0
        (.inr (actualFirstStationaryReferenceChannel432,e)))^2=
      (step.κ/384)*(Q e)^2:=by
    intro e
    simp only [Q,actualFirstUncutE1_432,actualFirstStationarySignedReference432,
      Pi.zero_apply,zero_sub,mul_pow,neg_sq,actualOrdinaryStationaryChannelScale_sq,Real.sq_sqrt hκ] <;> ring
  rw [Fintype.sum_sum_type]
  change (∑ p:Paper.Lattice (N*2)×HistTwo×Fin 3,(actualOrdinaryStationaryF1 A p)^2)+
      (step.κ/384)*(∑ e:(Paper.Lattice M×Fin 4)×Fin 3,(Q e)^2) ≤
    (∑ p:Paper.Lattice (N*2)×HistTwo×Fin 3,(actualOrdinaryStationaryF1 A p)^2)+
    ∑ p:ActualOrdinaryStationaryChannel×((Paper.Lattice M×Fin 4)×Fin 3),
      (actualFirstUncutE1_432 step data cutF A 0 (.inr p))^2
  apply add_le_add_left
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  calc
    _=∑ e:(Paper.Lattice M×Fin 4)×Fin 3,
      (actualFirstUncutE1_432 step data cutF A 0
        (.inr (actualFirstStationaryReferenceChannel432,e)))^2:=by
      apply Finset.sum_congr rfl
      intro e _
      exact (hp e).symm
    _≤_:=Finset.single_le_sum
      (fun h _=>Finset.sum_nonneg (fun e _=>sq_nonneg
        (actualFirstUncutE1_432 step data cutF A 0 (.inr (h,e)))))
      (Finset.mem_univ actualFirstStationaryReferenceChannel432)

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualFirstUncutReferenceRowLower432
