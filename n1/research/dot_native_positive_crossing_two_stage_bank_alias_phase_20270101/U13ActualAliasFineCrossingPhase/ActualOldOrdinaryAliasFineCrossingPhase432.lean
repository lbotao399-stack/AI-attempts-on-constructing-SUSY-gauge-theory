import ActualHistoryCenteredAliasGeometry432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Literal ordinary fine forward residue and parent carry, exact
alias phase across a physical cell crossing. No omitted phase when
r is the last fine offset; no startup Parseval statement. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryFineForwardCarry432(L:ℕ)(r:HistAlias L)(μ:Fin 4):ℤ:=
  if (r μ).val+1=L then 1 else 0

def actualOldOrdinaryFineForwardResidue432(L:ℕ)(hL:0<L)(r:HistAlias L)(μ:Fin 4):HistAlias L:=
  fun i=>if i=μ then ⟨((r i).val+1)%L,Nat.mod_lt _ hL⟩ else r i

theorem actualOldOrdinaryFineForwardOffset432(L:ℕ)(hL:0<L)(r:HistAlias L)(μ i:Fin 4):
    actualHistAliasOffset432 L (actualOldOrdinaryFineForwardResidue432 L hL r μ) i=
      actualHistAliasOffset432 L r i+(if i=μ then 1-(L:ℤ)*actualOldOrdinaryFineForwardCarry432 L r μ else 0):=by
  by_cases he:i=μ
  · subst i
    unfold actualHistAliasOffset432 actualOldOrdinaryFineForwardResidue432 actualOldOrdinaryFineForwardCarry432
    by_cases h:(r μ).val+1=L
    · simp [h]
      omega
    · have hh:(r μ).val+1<L:=by omega
      simp [h,Nat.mod_eq_of_lt hh]
      omega
  · simp [actualHistAliasOffset432,actualOldOrdinaryFineForwardResidue432,he]

theorem actualOldAliasScaledMomentumExact432(L:ℕ)(hL:0<L)(p:HistMomentum)(l:HistAlias L)(μ:Fin 4):
    histAliasMomentum L p l μ*(L:ℂ)=p μ+(2*Real.pi:ℂ)*(actualHistAliasOffset432 L l μ:ℂ):=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hoff:((actualHistAliasOffset432 L l μ:ℤ):ℂ)=
      ((l μ).val:ℂ)-(((L-1)/2:ℕ):ℂ):=by
    unfold actualHistAliasOffset432
    simp only [Int.cast_sub,Int.cast_natCast]
  rw [histAliasMomentum,hoff,div_mul_cancel₀ _ hLc]

def actualOldOrdinaryFineAliasPhase432(L:ℕ)(p:HistMomentum)(l r:HistAlias L):ℂ:=
  Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*(actualHistAliasOffset432 L r i:ℂ))

theorem actualOldOrdinaryFineAliasCrossingPhase432(L:ℕ)(hL:0<L)(p:HistMomentum)(l r:HistAlias L)(μ:Fin 4):
    Complex.exp (Complex.I*p μ*(actualOldOrdinaryFineForwardCarry432 L r μ:ℂ))*
      actualOldOrdinaryFineAliasPhase432 L p l (actualOldOrdinaryFineForwardResidue432 L hL r μ)=
      actualOldOrdinaryFineAliasPhase432 L p l r*Complex.exp (Complex.I*histAliasMomentum L p l μ):=by
  let q:=histAliasMomentum L p l μ
  let w:=actualOldOrdinaryFineForwardCarry432 L r μ
  let S:=∑i:Fin 4,histAliasMomentum L p l i*(actualHistAliasOffset432 L r i:ℂ)
  have hS:(∑i:Fin 4,histAliasMomentum L p l i*
    (actualHistAliasOffset432 L (actualOldOrdinaryFineForwardResidue432 L hL r μ) i:ℂ))=
      S+q*(1-(L:ℂ)*(w:ℂ)):=by
    calc
      _=∑i:Fin 4,histAliasMomentum L p l i*
        ((actualHistAliasOffset432 L r i:ℂ)+(if i=μ then 1-(L:ℂ)*(w:ℂ) else 0)):=by
        apply Finset.sum_congr rfl;intro i _
        rw [actualOldOrdinaryFineForwardOffset432 L hL r μ i]
        by_cases h:i=μ <;> simp [h,w]
      _=_:=by simp_rw [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true];rfl
  have hq:q*(L:ℂ)=p μ+(2*Real.pi:ℂ)*(actualHistAliasOffset432 L l μ:ℂ):=actualOldAliasScaledMomentumExact432 L hL p l μ
  have he:Complex.I*p μ*(w:ℂ)+Complex.I*(S+q*(1-(L:ℂ)*(w:ℂ)))=
      (Complex.I*S+Complex.I*q)+((-(actualHistAliasOffset432 L l μ)*w:ℤ):ℂ)*(2*Real.pi*Complex.I):=by
    push_cast
    calc
      _=Complex.I*S+Complex.I*q+Complex.I*(p μ-q*(L:ℂ))*(w:ℂ):=by ring
      _=_:=by rw [hq];ring
  unfold actualOldOrdinaryFineAliasPhase432
  rw [hS,←Complex.exp_add,he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,Complex.exp_add]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineForwardOffset432
#print axioms Step17Source.Occupied.HardTwo.actualOldAliasScaledMomentumExact432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineAliasCrossingPhase432
