import ActualOrdinaryQ1ResidueSchur432

/-! Actual complete normalized straight connector on the full
alias field. Exact reciprocal synthesis and its L^4 Parseval
convert the physical residue Schur price to before-L fibre
norm, including the genuine complex difference. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOrdinaryQ1AliasAction432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(i:Fin 4):ℂ:=
  ∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*a l i

theorem actualQ1ResidueFullAliasRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ):
    actualQ1ResidueMatrix432 step p *ᵥ
      (fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2)
        (actualA0FineResidue432 step e.1))=actualOrdinaryQ1AliasAction432 step p a:=by
  have he:(fun e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4=>
       actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2) (actualA0FineResidue432 step e.1))=
      ∑l:HistAlias step.L,actualX0ResidueAliasInput432 step l (a l):=by
    funext e
    rw [Finset.sum_apply]
    simp_rw [actualX0ResidueAliasInputPhase432]
    rfl
  rw [he]
  funext i
  unfold Matrix.mulVec dotProduct actualOrdinaryQ1AliasAction432
  simp_rw [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact actualQ1ResidueAliasRead432 step p l (a l) i

theorem actualQ1AliasRealBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ):
    (∑i:Fin 4,‖actualOrdinaryQ1AliasAction432 step p a i‖^2)≤
      (step.L:ℝ)^2*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=by
  let u:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ:=
    fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2) (actualA0FineResidue432 step e.1)
  have h:=actualQ1ResidueSchur432 step p hr hJ u
  unfold u at h
  rw [actualQ1ResidueFullAliasRead432,actualX0PhysicalResidueInputParseval432] at h
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  exact h.trans_eq (by field_simp [hL]; ring)

theorem actualQ1AliasDifferenceBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ):
    (∑i:Fin 4,‖actualOrdinaryQ1AliasAction432 step p a i-
      actualOrdinaryQ1AliasAction432 step (actualX0ResidueRealMomentum432 p) a i‖^2)≤
      (actualX0ResidueDifferenceCap432 step p)^2*(step.L:ℝ)^2*
        (∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=by
  let u:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ:=
    fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2) (actualA0FineResidue432 step e.1)
  have h:=actualQ1ResidueDifferenceSchur432 step p hSmall hJ u
  unfold u at h
  rw [Matrix.sub_mulVec,actualQ1ResidueFullAliasRead432,actualQ1ResidueFullAliasRead432,
    actualX0PhysicalResidueInputParseval432] at h
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  exact h.trans_eq (by field_simp [hL]; ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualQ1AliasDifferenceBound432
