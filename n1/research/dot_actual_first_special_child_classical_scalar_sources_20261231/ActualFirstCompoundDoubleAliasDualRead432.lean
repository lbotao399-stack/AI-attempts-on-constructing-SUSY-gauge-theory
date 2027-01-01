import ActualFirstHardFineWilsonDualSquare432
import ActualOrdinaryPhysicalQuotientNoise432

/-! Literal double hard/soft physical alias current lift and
diagonal covariance. Hard stage is deterministic; no fake
ActualOrdinaryHistoryStep for hard2 with an arbitrary κ.
The ordinary soft filter is used ONLY in the transverse dual
after the actual rooted-to-centered physical gradient rebind.
Source-only native candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHardTwoAliasQLineAt432 (p:HistMomentum)(l:HistAlias 2)(i:Fin 4):
    histQ (histAliasMomentum 2 p l) i*histLine 2 (histAliasMomentum 2 p l) i=
      histQ p i:=by
  let d:ActualHistoryIntShift432:=fun i=>(l i).val
  have he:histAliasMomentum 2 p l=
      histScale 2 (actualHistoryMomentumTranslate432 p d):=by
    funext j
    unfold histAliasMomentum histScale actualHistoryMomentumTranslate432 d
    push_cast
    norm_num
  rw [he,actualHistLineQChain432 2 (by decide),actualHistQPeriod432]

def actualFirstCompoundMidDualLift432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(j:Fin 4→ℂ):Fin 4→ℂ:=
  fun i=>star (histFilter step.L step.J (histAliasMomentum step.L p l) i)*j i

def actualFirstCompoundHardDualLift432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(h:HistAlias 2)(j:Fin 4→ℂ):Fin 4→ℂ:=
  fun i=>star (histLine 2 (histAliasMomentum 2 (histAliasMomentum step.L p l) h) i)*
    actualFirstCompoundMidDualLift432 step p l j i

theorem actualFirstCompoundMidDualTransverse432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(j:Fin 4→ℂ)
    (hj:∑i:Fin 4,star (histQ p i)*j i=0):
    ∑i:Fin 4,star (histQ (histAliasMomentum step.L p l) i)*
      actualFirstCompoundMidDualLift432 step p l j i=0:=by
  unfold actualFirstCompoundMidDualLift432
  calc
    _=∑i:Fin 4,star (histFilter step.L step.J
      (histAliasMomentum step.L p l) i*histQ (histAliasMomentum step.L p l) i)*j i:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [star_mul]
      ring
    _=∑i:Fin 4,star (actualOrdinaryQuotientBox432 step p l*histQ p i)*j i:=by
      simp_rw [actualOrdinaryAliasQFilter432]
    _=star (actualOrdinaryQuotientBox432 step p l)*
      (∑i:Fin 4,star (histQ p i)*j i):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [star_mul]
      ring
    _=0:=by rw [hj,mul_zero]

theorem actualFirstCompoundHardDualTransverse432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(h:HistAlias 2)(j:Fin 4→ℂ)
    (hj:∑i:Fin 4,star (histQ p i)*j i=0):
    ∑i:Fin 4,star (histQ (histAliasMomentum 2 (histAliasMomentum step.L p l) h) i)*
      actualFirstCompoundHardDualLift432 step p l h j i=0:=by
  let q:=histAliasMomentum step.L p l
  unfold actualFirstCompoundHardDualLift432
  calc
    _=∑i:Fin 4,star (histQ (histAliasMomentum 2 q h) i*
      histLine 2 (histAliasMomentum 2 q h) i)*
        actualFirstCompoundMidDualLift432 step p l j i:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [star_mul]
      ring
    _=∑i:Fin 4,star (histQ q i)*actualFirstCompoundMidDualLift432 step p l j i:=by
      simp_rw [actualHardTwoAliasQLineAt432]
    _=0:=actualFirstCompoundMidDualTransverse432 step p l j hj

/-- Algebraic double alias covariance contraction on the actual
hard pole split, real current interpretation comes from the true
physical mesh and Legendre square. Each hard alias is retained
once; one genuine soft κ^-1 term. -/
theorem actualFirstCompoundDoubleAliasDualRead432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(j:Fin 4→ℂ)
    (hs:actualHardTwoPoleSplit.s (histScale step.L p)≠0)(hκ:step.κ≠0)
    (hδ:∀l:HistAlias step.L,
      histDelta (histScale 2 (histAliasMomentum step.L p l))≠0):
    (1/(32*(step.L:ℂ)^4))*(∑l:HistAlias step.L,∑h:HistAlias 2,∑i:Fin 4,
      let q:=histAliasMomentum step.L p l
      let k:=histAliasMomentum 2 q h
      star (j i)*(histFilter step.L step.J q i*histFilterStar step.L step.J q i*
        (histLine 2 k i*histLine 2 (-k) i/histDelta k))*j i)+
      (1/(2*(step.κ:ℂ)))*(∑i:Fin 4,star (j i)*j i)=
    (1/2:ℂ)*(∑i:Fin 4,star (j i)*
      (actualOrdinaryPoleStep actualHardTwoPoleSplit step).Gmer p i*j i):=by
  let f:=fun (l:HistAlias step.L)(i:Fin 4)=>
    let q:=histAliasMomentum step.L p l
    star (j i)*(histFilter step.L step.J q i*histFilterStar step.L step.J q i*
      actualHardTwoPoleSplit.Gmer q i)*j i
  have hh (l:HistAlias step.L):
      (∑h:HistAlias 2,∑i:Fin 4,
        let q:=histAliasMomentum step.L p l
        let k:=histAliasMomentum 2 q h
        star (j i)*(histFilter step.L step.J q i*histFilterStar step.L step.J q i*
          (histLine 2 k i*histLine 2 (-k) i/histDelta k))*j i)=
      16*(∑i:Fin 4,f l i):=by
    let q:=histAliasMomentum step.L p l
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [actualHardTwoPoleFullCovariance432 q i (hδ l)]
    simp_rw [←mul_assoc,←Finset.sum_mul,Finset.mul_sum]
    ring
  simp_rw [hh,←Finset.mul_sum]
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  rw [show (1/(32*(step.L:ℂ)^4))* (16 * ∑l,∑i,f l i)=
      (1/(2*(step.L:ℂ)^4))*∑l,∑i,f l i by field_simp [hL] <;> ring]
  unfold f
  exact actualHardSoftDualCurrentRead432 step p j hs hκ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundHardDualTransverse432
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundDoubleAliasDualRead432
