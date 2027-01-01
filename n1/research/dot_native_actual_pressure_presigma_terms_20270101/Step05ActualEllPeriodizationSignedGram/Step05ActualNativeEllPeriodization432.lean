import Step05ActualNativeEllComplexRealRead432
import ActualOldNativeFlatJCurvatureMode432

/-! Exact entire physical lift sum equals the same native finite
periodized flat ell matrix, retaining endpoint multiplicity and
the same color delta. Not an independent row or finite cutoff. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativeComplexEllPeriodization432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (F:Site N.val×HistTwo×Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3)
    (hAbs:∀q:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q|)):
    rawTopNativeComplexEll432 steps row F e=
      ∑r:Site N.val×HistTwo×Fin 3,
        (actualOldUncutFlatCanonical432 (restrictActualRealMomentum
          (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
          e.1 r.1 e.2.1 r.2.1 e.2.2 r.2.2:ℂ)*F r:=by
  classical
  let H:=restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)
  let C:=fun z q=>rawTopOriginalEllCoeff432 steps row z e.2.1 q
  let f:=fun (r:Site N.val×HistTwo×Fin 3)(z:LiftVector)=>
    (if endSigned e.1 (canonicalRoute z)=r.1 then (C z r.2.1:ℂ)*(if e.2.2=r.2.2 then 1 else 0) else 0)*F r
  have hSumm(r:Site N.val×HistTwo×Fin 3):Summable (f r):=by
    apply Summable.of_norm_bounded ((hAbs r.2.1).mul_right ‖F r‖)
    intro z
    by_cases hz:endSigned e.1 (canonicalRoute z)=r.1 <;> by_cases hc:e.2.2=r.2.2 <;>
      simp [f,C,hz,hc,norm_mul,Complex.norm_real,Real.norm_eq_abs] <;> positivity
  have hRead(r:Site N.val×HistTwo×Fin 3):
    (actualOldUncutFlatCanonical432 H e.1 r.1 e.2.1 r.2.1 e.2.2 r.2.2:ℂ)*F r=
      ∑'z:LiftVector,f r z:=by
    unfold actualOldUncutFlatCanonical432
    rw [Complex.ofReal_tsum,←tsum_mul_right]
    apply tsum_congr
    intro z
    by_cases hz:endSigned e.1 (canonicalRoute z)=r.1 <;> by_cases hc:e.2.2=r.2.2 <;> simp [f,C,H,hz,hc,rawTopOriginalEllCoeff432]
  change rawTopNativeComplexEll432 steps row F e=∑r:Site N.val×HistTwo×Fin 3, (actualOldUncutFlatCanonical432 H e.1 r.1 e.2.1 r.2.1 e.2.2 r.2.2:ℂ)*F r
  simp_rw [hRead]
  rw [←Summable.tsum_finsetSum (fun r _=>hSumm r)]
  unfold rawTopNativeComplexEll432
  apply tsum_congr
  intro z
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 3)]
  have hsite(y:Site N.val):
      (∑q:HistTwo,∑d:Fin 3,f (y,q,d) z)=
      if endSigned e.1 (canonicalRoute z)=y then
        ∑q:HistTwo,(C z q:ℂ)*F (y,q,e.2.2) else 0:=by
    by_cases hy:endSigned e.1 (canonicalRoute z)=y
    · rw [if_pos hy]
      apply Finset.sum_congr rfl
      intro q _
      unfold f
      simp only [hy,if_true]
      rw [Finset.sum_eq_single e.2.2]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
      · simp
    · simp [f,hy]
  simp_rw [hsite]
  rw [Finset.sum_eq_single (endSigned e.1 (canonicalRoute z))]
  · simp [C]
  · intro y _ hy;simp [Ne.symm hy]
  · simp

theorem rawTopNativeComplexFineCurlAuthorEq432(A:Link N.val→Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3):
    rawTopNativeComplexFineCurl432 A e=
      actualOldNativeComplexCurl432 (fun x j=>A (x,j.1) j.2) ((e.1,e.2.1),e.2.2):=rfl

theorem rawTopNativeComplexJRealFineRead432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(t:Fin 2)
    (hAbs:∀q:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q|)):
    actualOldNativeFlatJCurvature432 (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot
      (actualOldNativeComplexCurl432 (fun x j=>(A (x,j.1) j.2:ℂ))) ((e.1,e.2.1),t,e.2.2)=
      if t=0 then ((Real.sqrt row.cdfine*rawTopOrdinaryPhysicalFineTaylorF432 N A e 1):ℂ)
      else (rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e 1:ℂ):=by
  unfold actualOldNativeFlatJCurvature432
  by_cases ht:t=0
  · rw [if_pos ht,if_pos ht]
    change (Real.sqrt row.cdfine:ℂ)*actualOldNativeComplexCurl432 (fun x j=>(A (x,j.1) j.2:ℂ)) ((e.1,e.2.1),e.2.2)=_
    rw [rawTopNativeComplexFineCurlRealRead432,rawTopNativeComplexFineCurlAuthorEq432]
  · rw [if_neg ht,if_neg ht,rawTopNativeComplexEllRealRead432,rawTopNativeComplexEllPeriodization432 steps row _ e hAbs]
    simp_rw [rawTopNativeComplexFineCurlAuthorEq432]
    exact Equiv.sum_comp (Equiv.prodAssoc (Site N.val) HistTwo (Fin 3))
      (fun q:Site N.val×HistTwo×Fin 3=>
        (actualOldUncutFlatCanonical432 (restrictActualRealMomentum
          (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
          e.1 q.1 e.2.1 q.2.1 e.2.2 q.2.2:ℂ)*
          actualOldNativeComplexCurl432 (fun x j=>(A (x,j.1) j.2:ℂ)) ((q.1,q.2.1),q.2.2))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexEllPeriodization432
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexJRealFineRead432
