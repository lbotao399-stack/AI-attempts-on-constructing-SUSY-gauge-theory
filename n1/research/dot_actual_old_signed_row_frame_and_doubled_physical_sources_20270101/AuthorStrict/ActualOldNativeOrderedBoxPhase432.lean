import ActualOldNativeOrderedDrawCore432
import ActualOldNativeFineModeIndexEquiv432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
theorem actualOldNativeOrderedDrawPhaseFactor432 (L J:ℕ)(p:HistMomentum)
    (d:ActualA0NativeOrderedDraw432 L J):
    Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualA0NativeOrderedDrawOffset432 L J d i:ℂ)))=
      ∏j:Fin J,∏i:Fin 4,Complex.exp (Complex.I*(((d j i).val:ℂ)-(((L-1)/2:ℕ):ℂ))*p i):=by
  unfold actualA0NativeOrderedDrawOffset432
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  have h:(((L-1:ℕ):ℤ)/2:ℤ)=(((L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
  have hc:((((L-1:ℕ):ℤ)/2:ℤ):ℂ)=(((L-1)/2:ℕ):ℂ):=by simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) h
  rw [hc]
  ring
theorem actualOldNativeOrderedBoxPhase432(L J:ℕ)(hL:0<L)(p:HistMomentum):
    (1/(L:ℂ)^(4*J))*∑d:ActualA0NativeOrderedDraw432 L J,
      Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualA0NativeOrderedDrawOffset432 L J d i:ℂ)))=
      histBox L p^J:=by
  classical
  simp_rw [actualOldNativeOrderedDrawPhaseFactor432]
  let f:Fin 4→Fin L→ℂ:=fun i j=>Complex.exp (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*p i)
  have hs1:(∑d:ActualA0NativeOrderedDraw432 L J,∏j:Fin J,∏i:Fin 4,f i (d j i))=
      (∑r:HistAlias L,∏i:Fin 4,f i (r i))^J:=by
    simpa [ActualA0NativeOrderedDraw432,HistAlias,Finset.prod_const] using
      (Finset.sum_prod_piFinset (ι:=Fin J) (Finset.univ:Finset (HistAlias L))
        (fun _ r=>∏i:Fin 4,f i (r i)))
  have hs2:(∑r:HistAlias L,∏i:Fin 4,f i (r i))=∏i:Fin 4,∑j:Fin L,f i j:=by
    simpa [HistAlias] using
      (Finset.sum_prod_piFinset (ι:=Fin 4) (Finset.univ:Finset (Fin L)) f)
  change (1/(L:ℂ)^(4*J))*(∑d:ActualA0NativeOrderedDraw432 L J,∏j:Fin J,∏i:Fin 4,f i (d j i))=_
  rw [hs1,hs2]
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  unfold histBox
  change (1/(L:ℂ)^(4*J))*(∏i:Fin 4,∑j:Fin L,f i j)^J=(∏i:Fin 4,(∑j:Fin L,f i j)/(L:ℂ))^J
  rw [Finset.prod_div_distrib,Finset.prod_const,show (Finset.univ:Finset (Fin 4)).card=4 by decide,div_pow,←pow_mul]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedBoxPhase432
