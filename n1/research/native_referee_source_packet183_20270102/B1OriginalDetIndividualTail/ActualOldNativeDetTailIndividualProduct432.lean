import ActualOldNativeWindowDeterminantNumericalRole432
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Exponential
/-! Every original ordered determinant tail exactly once, with native
physical color endpoints, reference sign and all intermediate colors
retained. Exact individual-label product, not just signed degree sum. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
noncomputable section
variable {E:Type}[Fintype E][DecidableEq E]
local notation "Col"=>E×Fin 3
abbrev ActualOldNativeWindowTailRoster432(E:Type):Type:=Σ i:E×Fin 3,Σ k:ℕ,(E×Fin 3)×(Fin k→E×Fin 3)
abbrev ActualOldNativeCovTailRoster432(E:Type):Type:=Σ k:ℕ,(E×Fin 3)×(Fin k→E×Fin 3)
abbrev ActualOldNativeDetTailRoster432(E:Type):Type:=ActualOldNativeWindowTailRoster432 E⊕
    (ActualOldNativeWindowTailRoster432 E⊕ActualOldNativeCovTailRoster432 E)

def actualOldNativeDetTailDecode432:ActualOldNativeDetTailRoster432 E→ActualFirstPhysicalDeterminantLabel432 E
  | .inl ⟨i,⟨k,x,p⟩⟩=>.windowTail false i x k p
  | .inr (.inl ⟨i,⟨k,x,p⟩⟩)=>.windowTail true i x k p
  | .inr (.inr ⟨k,i,p⟩)=>.covarianceTail i k p

theorem actualOldNativeDetTailDecodeInjective432:Function.Injective (actualOldNativeDetTailDecode432 (E:=E)):=by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · rcases a with ⟨i,k,x,p⟩;rcases b with ⟨j,l,y,q⟩
    cases h
    rfl
  · rcases a with ⟨i,k,x,p⟩;rcases b with b|b
    · rcases b with ⟨j,l,y,q⟩;cases h
    · rcases b with ⟨l,j,q⟩;cases h
  · rcases b with ⟨i,k,x,p⟩;rcases a with a|a
    · rcases a with ⟨j,l,y,q⟩;cases h
    · rcases a with ⟨l,j,q⟩;cases h
  · rcases a with a|a <;> rcases b with b|b
    · rcases a with ⟨i,k,x,p⟩;rcases b with ⟨j,l,y,q⟩;cases h;rfl
    · rcases a with ⟨i,k,x,p⟩;rcases b with ⟨l,j,q⟩;cases h
    · rcases a with ⟨k,i,p⟩;rcases b with ⟨j,l,y,q⟩;cases h
    · rcases a with ⟨k,i,p⟩;rcases b with ⟨l,j,q⟩;cases h;rfl

theorem actualOldNativeDetTailDecodeComplete432(l:ActualFirstPhysicalDeterminantLabel432 E)
    (h:∀e:E,l≠.localPair e):∃j,actualOldNativeDetTailDecode432 j=l:=by
  cases l with
  | localPair e=>exact False.elim (h e rfl)
  | windowTail ref i x k p=>cases ref <;> first | exact ⟨.inl ⟨i,k,x,p⟩,rfl⟩ | exact ⟨.inr (.inl ⟨i,k,x,p⟩),rfl⟩
  | covarianceTail i k p=>exact ⟨.inr (.inr ⟨k,i,p⟩),rfl⟩

abbrev ActualOldNativeDetOriginalTailLabel432(E:Type):Type:=
    {l:ActualFirstPhysicalDeterminantLabel432 E // ∀e:E,l≠.localPair e}
def actualOldNativeDetOriginalTailDecode432 (j:ActualOldNativeDetTailRoster432 E):ActualOldNativeDetOriginalTailLabel432 E:=
  ⟨actualOldNativeDetTailDecode432 j,by
    intro e h
    rcases j with j|j
    · rcases j with ⟨i,k,x,p⟩;cases h
    · rcases j with j|j
      · rcases j with ⟨i,k,x,p⟩;cases h
      · rcases j with ⟨k,i,p⟩;cases h⟩
def actualOldNativeDetOriginalTailEquiv432:ActualOldNativeDetTailRoster432 E≃ActualOldNativeDetOriginalTailLabel432 E:=
  Equiv.ofBijective actualOldNativeDetOriginalTailDecode432 ⟨by
    intro j k h
    exact actualOldNativeDetTailDecodeInjective432 (congrArg Subtype.val h),by
    intro l
    obtain ⟨j,hj⟩:=actualOldNativeDetTailDecodeComplete432 l.val l.property
    exact ⟨j,Subtype.ext hj⟩⟩

theorem actualOldNativeDetHalfSummableAbs432{J:Type}(f:J→ℝ)(h:Summable (fun j=>Real.sqrt |f j|)):
    Summable (fun j=>|(f j)|):=by
  classical
  let C:=∑' j,Real.sqrt |f j|
  have hC(j:J):Real.sqrt |f j|≤C:=by
    simpa [C] using h.sum_le_tsum ({j}:Finset J) (fun _ _=>Real.sqrt_nonneg _)
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) ?_ (h.mul_left C)
  intro j
  calc
    |f j|=(Real.sqrt |f j|)^2:=(Real.sq_sqrt (abs_nonneg _)).symm
    _=(Real.sqrt |f j|)*(Real.sqrt |f j|):=by ring
    _≤C*Real.sqrt |f j|:=mul_le_mul_of_nonneg_right (hC j) (Real.sqrt_nonneg _)

theorem actualOldNativeDetTailIndividualHalfSummable432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (hW:∀ref i,Summable (fun k:ℕ=>∑x:Col,∑p:Fin k→Col,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k p)|))
    (hC:∀i:Col,Summable (fun k:ℕ=>∑p:Fin k→Col,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k p)|)):
    Summable (fun j:ActualOldNativeDetTailRoster432 E=>Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (actualOldNativeDetTailDecode432 j)|):=by
  classical
  let f:=fun l:ActualFirstPhysicalDeterminantLabel432 E=>Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat l|
  have hw(ref:Bool)(i:Col):Summable (fun j:Σ k:ℕ,Col×(Fin k→Col)=>f (.windowTail ref i j.2.1 j.1 j.2.2)):=by
    apply (summable_sigma_of_nonneg (fun _=>Real.sqrt_nonneg _)).2
    refine ⟨fun _=>Summable.of_finite,?_⟩
    simpa only [tsum_fintype,Fintype.sum_prod_type,f] using hW ref i
  have hwFull(ref:Bool):Summable (fun j:ActualOldNativeWindowTailRoster432 E=>f (.windowTail ref j.1 j.2.2.1 j.2.1 j.2.2.2)):=by
    apply (summable_sigma_of_nonneg (fun _=>Real.sqrt_nonneg _)).2
    exact ⟨hw ref,Summable.of_finite⟩
  have hc0:Summable (fun k:ℕ=>∑i:Col,∑p:Fin k→Col,f (.covarianceTail i k p)):=by
    have hfin(s:Finset Col):Summable (fun k:ℕ=>∑i∈s,∑p:Fin k→Col,f (.covarianceTail i k p)):=by
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert i s hi ih=>
        simp_rw [Finset.sum_insert hi]
        exact (hC i).add ih
    exact hfin Finset.univ
  have hc:Summable (fun j:ActualOldNativeCovTailRoster432 E=>f (.covarianceTail j.2.1 j.1 j.2.2)):=by
    apply (summable_sigma_of_nonneg (fun _=>Real.sqrt_nonneg _)).2
    refine ⟨fun _=>Summable.of_finite,?_⟩
    simpa only [tsum_fintype,Fintype.sum_prod_type] using hc0
  apply Summable.sum
  · exact hwFull false
  · apply Summable.sum
    · exact hwFull true
    · exact hc

theorem actualOldNativeDetTailIndividualProduct432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (hW:∀ref i,Summable (fun k:ℕ=>∑x:Col,∑p:Fin k→Col,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k p)|))
    (hC:∀i:Col,Summable (fun k:ℕ=>∑p:Fin k→Col,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k p)|)):
    let f:=fun l:ActualFirstPhysicalDeterminantLabel432 E=>actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat l
    let Ftail:ℝ:=(∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,f (.windowTail false i x k p))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,f (.windowTail true i x k p))+
      (∑'k:ℕ,∑i:Col,∑p:Fin k→Col,f (.covarianceTail i k p))
    HasProd (fun j:ActualOldNativeDetTailRoster432 E=>1+(Complex.exp (-(f (actualOldNativeDetTailDecode432 j):ℂ))-1)) (Complex.exp (-(Ftail:ℂ))):=by
  classical
  intro f Ftail
  let t:=fun j:ActualOldNativeDetTailRoster432 E=>f (actualOldNativeDetTailDecode432 j)
  have hhalf:=actualOldNativeDetTailIndividualHalfSummable432 A Aflat O Oflat hW hC
  have ha:Summable (fun j=>|t j|):=actualOldNativeDetHalfSummableAbs432 t hhalf
  have hsum:Summable t:=Summable.of_norm_bounded ha (by intro j;rw [Real.norm_eq_abs])
  have h0:=hsum.comp_injective Sum.inl_injective
  have h12:=hsum.comp_injective Sum.inr_injective
  have h1:=h12.comp_injective Sum.inl_injective
  have h2:=h12.comp_injective Sum.inr_injective
  have hwf(ref:Bool)(i:Col):Summable (fun j:Σ k:ℕ,Col×(Fin k→Col)=>f (.windowTail ref i j.2.1 j.1 j.2.2)):=by
    have hh:Summable (fun j:Σ k:ℕ,Col×(Fin k→Col)=>Real.sqrt |f (.windowTail ref i j.2.1 j.1 j.2.2)|):=by
      apply (summable_sigma_of_nonneg (fun _=>Real.sqrt_nonneg _)).2
      refine ⟨fun _=>Summable.of_finite,?_⟩
      simpa only [tsum_fintype,Fintype.sum_prod_type,f] using hW ref i
    exact Summable.of_norm_bounded (actualOldNativeDetHalfSummableAbs432 _ hh) (fun _=>by rw [Real.norm_eq_abs])
  have hwTot(ref:Bool)(h:Summable (fun j:ActualOldNativeWindowTailRoster432 E=>f (.windowTail ref j.1 j.2.2.1 j.2.1 j.2.2.2))):
      (∑'j:ActualOldNativeWindowTailRoster432 E,f (.windowTail ref j.1 j.2.2.1 j.2.1 j.2.2.2))=∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,f (.windowTail ref i x k p):=by
    rw [h.tsum_sigma,tsum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hwf ref i).tsum_sigma]
    simp only [tsum_fintype,Fintype.sum_prod_type]
  have H0:Summable (fun j:ActualOldNativeWindowTailRoster432 E=>f (.windowTail false j.1 j.2.2.1 j.2.1 j.2.2.2)):=h0
  have H1:Summable (fun j:ActualOldNativeWindowTailRoster432 E=>f (.windowTail true j.1 j.2.2.1 j.2.1 j.2.2.2)):=h1
  have H2:Summable (fun j:ActualOldNativeCovTailRoster432 E=>f (.covarianceTail j.2.1 j.1 j.2.2)):=h2
  have ht:(∑'j,t j)=Ftail:=by
    rw [Summable.tsum_sum h0 h12]
    change (∑'i:ActualOldNativeWindowTailRoster432 E,(t ∘ Sum.inl) i)+
      (∑'i:ActualOldNativeWindowTailRoster432 E⊕ActualOldNativeCovTailRoster432 E,(t ∘ Sum.inr) i)=Ftail
    rw [Summable.tsum_sum h1 h2]
    change (∑'j:ActualOldNativeWindowTailRoster432 E,f (.windowTail false j.1 j.2.2.1 j.2.1 j.2.2.2))+
      ((∑'j:ActualOldNativeWindowTailRoster432 E,f (.windowTail true j.1 j.2.2.1 j.2.1 j.2.2.2))+
        (∑'j:ActualOldNativeCovTailRoster432 E,f (.covarianceTail j.2.1 j.1 j.2.2)))=Ftail
    rw [hwTot false H0,hwTot true H1,H2.tsum_sigma]
    simp only [tsum_fintype,Fintype.sum_prod_type,Ftail] <;> ring
  have hcomplex:Summable (fun j=>-(t j:ℂ)):=Summable.of_norm_bounded ha (by intro j;simp [Complex.norm_real,Real.norm_eq_abs])
  have htsum:(∑'j:ActualOldNativeDetTailRoster432 E,-(t j:ℂ))=-(Ftail:ℂ):=by
    rw [tsum_neg,←Complex.ofReal_tsum,ht]
  rw [←htsum]
  have hlim:=Complex.continuous_exp.continuousAt.tendsto.comp hcomplex.hasSum
  apply hlim.congr
  intro s
  change Complex.exp (∑j∈s,-(t j:ℂ))=∏j∈s,(1+(Complex.exp (-(f (actualOldNativeDetTailDecode432 j):ℂ))-1))
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  ring
theorem actualOldNativeDetOriginalTailProduct432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (hW:∀ref i,Summable (fun k:ℕ=>∑x:Col,∑p:Fin k→Col,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k p)|))
    (hC:∀i:Col,Summable (fun k:ℕ=>∑p:Fin k→Col,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k p)|)):
    let f:=fun l:ActualFirstPhysicalDeterminantLabel432 E=>actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat l
    let Ftail:ℝ:=(∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,f (.windowTail false i x k p))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,f (.windowTail true i x k p))+
      (∑'k:ℕ,∑i:Col,∑p:Fin k→Col,f (.covarianceTail i k p))
    HasProd (fun j:ActualOldNativeDetOriginalTailLabel432 E=>1+(Complex.exp (-(f j.val:ℂ))-1)) (Complex.exp (-(Ftail:ℂ))) :=by
  classical
  intro f Ftail
  apply (actualOldNativeDetOriginalTailEquiv432 (E:=E)).hasProd_iff.mp
  exact actualOldNativeDetTailIndividualProduct432 A Aflat O Oflat hW hC

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailDecodeInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailDecodeComplete432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailIndividualHalfSummable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailIndividualProduct432

#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOriginalTailEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOriginalTailProduct432
