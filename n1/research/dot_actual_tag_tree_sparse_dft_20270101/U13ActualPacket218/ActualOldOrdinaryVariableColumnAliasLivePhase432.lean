import ActualOldOrdinaryAliasFineCrossingPhase432
import ActualFirstVariableBox432
import Mathlib.Data.ZMod.Basic
/-! Actual original ordered m-fold centered displacement roster. For
each draw precisely one centered residue r makes r+offset divisible
by L. On that live term, the physical quotient phase and inverse
alias phase cancel to the literal fine alias displacement phase.
No independent random cell or omission of wrapped read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryVariableLiveResidue432(L m:ℕ)[NeZero L]
    (d:ActualFirstVariableOffsetChoice L m):HistAlias L:=
  fun i=>⟨((((L-1)/2:ℕ):ZMod L)-(actualFirstVariableOffset L m d i:ZMod L)).val,ZMod.val_lt _⟩

theorem actualOldOrdinaryVariableLiveResidueExact432(L m:ℕ)[NeZero L]
    (d:ActualFirstVariableOffsetChoice L m)(r:HistAlias L):
    (∀i:Fin 4,(L:ℤ)∣actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i)↔
      r=actualOldOrdinaryVariableLiveResidue432 L m d:=by
  constructor
  · intro h
    funext i;apply Fin.ext
    have hz:= (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mpr (h i)
    unfold actualHistAliasOffset432 at hz
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast] at hz
    have hx:(r i).val=(actualOldOrdinaryVariableLiveResidue432 L m d i).val:=by
      have he:((r i).val:ZMod L)=(((L-1)/2:ℕ):ZMod L)-(actualFirstVariableOffset L m d i:ZMod L):=by
        calc
          _=((r i).val:ZMod L)-(((L-1)/2:ℕ):ZMod L)+(actualFirstVariableOffset L m d i:ZMod L)+
              ((((L-1)/2:ℕ):ZMod L)-(actualFirstVariableOffset L m d i:ZMod L)):=by abel
          _=_:=by rw [hz,zero_add]
      have hv:=congrArg ZMod.val he
      simpa [actualOldOrdinaryVariableLiveResidue432,ZMod.val_natCast,Nat.mod_eq_of_lt (r i).isLt] using hv
    exact hx
  · rintro rfl i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp
    unfold actualHistAliasOffset432 actualOldOrdinaryVariableLiveResidue432
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
    rw [ZMod.natCast_zmod_val]
    abel

theorem actualOldOrdinaryVariableLiveAliasPhase432(L m:ℕ)(hL:0<L)(p:HistMomentum)
    (l r:HistAlias L)(d:ActualFirstVariableOffsetChoice L m)
    (hLive:∀i:Fin 4,(L:ℤ)∣actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i):
    (actualOldOrdinaryFineAliasPhase432 L p l r)⁻¹*
      Complex.exp (Complex.I*∑i:Fin 4,p i*
        (((actualHistAliasOffset432 L r i+actualFirstVariableOffset L m d i)/(L:ℤ):ℤ):ℂ))=
      Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*(actualFirstVariableOffset L m d i:ℂ)):=by
  let q:=histAliasMomentum L p l
  let a:=actualHistAliasOffset432 L l
  let b:=actualHistAliasOffset432 L r
  let s:=actualFirstVariableOffset L m d
  let g:=fun i:Fin 4=>(b i+s i)/(L:ℤ)
  have hG(i:Fin 4):(L:ℤ)*g i=b i+s i:=by
    dsimp [g];rw [Int.mul_comm,Int.ediv_mul_cancel (hLive i)]
  have hQ(i:Fin 4):q i*(L:ℂ)=p i+(2*Real.pi:ℂ)*(a i:ℂ):=
    actualOldAliasScaledMomentumExact432 L hL p l i
  have hh(i:Fin 4):-(q i*(b i:ℂ))+p i*(g i:ℂ)=q i*(s i:ℂ)-
      (2*Real.pi:ℂ)*(a i:ℂ)*(g i:ℂ):=by
    have hGc:((L:ℂ)*(g i:ℂ))=(b i:ℂ)+(s i:ℂ):=by exact_mod_cast hG i
    calc
      _=-(q i*(b i:ℂ))+(q i*(L:ℂ)-(2*Real.pi:ℂ)*(a i:ℂ))*(g i:ℂ):=by rw [hQ];ring
      _=q i*((L:ℂ)*(g i:ℂ)-(b i:ℂ))-(2*Real.pi:ℂ)*(a i:ℂ)*(g i:ℂ):=by ring
      _=_:=by rw [hGc];ring
  unfold actualOldOrdinaryFineAliasPhase432
  rw [←Complex.exp_neg,←Complex.exp_add]
  have he:-(Complex.I*∑i:Fin 4,q i*(b i:ℂ))+Complex.I*∑i:Fin 4,p i*(g i:ℂ)=
      Complex.I*∑i:Fin 4,q i*(s i:ℂ)+
        ((-(∑i:Fin 4,a i*g i):ℤ):ℂ)*(2*Real.pi*Complex.I):=by
    rw [←mul_neg,←mul_add,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    simp_rw [hh,Finset.sum_sub_distrib]
    push_cast
    have hx:(∑i:Fin 4,(2*Real.pi:ℂ)*(a i:ℂ)*(g i:ℂ))=
        (2*Real.pi:ℂ)*∑i:Fin 4,(a i:ℂ)*(g i:ℂ):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    rw [hx]
    ring
  change Complex.exp (-(Complex.I*∑i:Fin 4,q i*(b i:ℂ))+Complex.I*∑i:Fin 4,p i*(g i:ℂ))=_
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableLiveResidueExact432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableLiveAliasPhase432
