import ActualOldUncutPhysicalJMode432

/-! Exact old centered E1 curvature row equals the actual native
full J matrix acting on the same physical linear curl. Absolute
sums allow the literal old ell lifted coefficients to be grouped
by the actual physical endpoint once. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

theorem actualOldUncutEllReindex432{A D:Type}[Fintype D]
    (sym:FlatSymbol A D)(h:ActualOldFourierSymbolReceipt432 sym)
    (x:Site N.val)(a:A)(c:Fin 3)(v:Site N.val×D×Fin 3→ℝ):
    (∑r:Site N.val×D×Fin 3,
      actualOldUncutFlatCanonical432 sym x r.1 a r.2.1 c r.2.2*v r)=
      ∑'z:LiftVector,∑b:D,actualPhysicalFourierCoefficient sym z a b*
        v (endSigned x (canonicalRoute z),b,c):=by
  classical
  have hi:∀r:Site N.val×D×Fin 3,Summable (fun z:LiftVector=>
      (if endSigned x (canonicalRoute z)=r.1 then
        actualPhysicalFourierCoefficient sym z a r.2.1*(if c=r.2.2 then 1 else 0) else 0)*v r):=by
    intro r
    apply Summable.mul_right
    apply Summable.of_norm_bounded (h.absolute a r.2.1)
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=r.1 <;> by_cases hc:c=r.2.2 <;>
      simp [hz,hc,Real.norm_eq_abs]
  unfold actualOldUncutFlatCanonical432
  simp_rw [tsum_mul_right]
  rw [←tsum_sum (fun r _=>hi r)]
  congr 1
  funext z
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (endSigned x (canonicalRoute z))]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem actualOldCenteredFineE1JRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(A:FirstStationaryPotential N)(B0:FirstStationaryPotential M)
    (hell:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)))
    (f:FC F):
    (actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC A B0 (.inl f):ℂ)=
      actualOldPhysicalJCurvature432 (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot
        (fun e=>(actualOrdinaryStationaryF1 A
          (actualCenteredFineCoord N step.L cutF (siteEquiv N cutF e.1.1),e.1.2,e.2):ℂ)) f:=by
  unfold actualOldUncutCenteredFlatFineLinear432 actualOldPhysicalJCurvature432
  by_cases h:f.2.1=0
  · simp [h,actualOldOrdinaryStationaryReferenceE1]
  · simp only [h,if_false,actualOldOrdinaryStationaryReferenceE1]
    unfold actualOldOrdinaryStationaryEll0 actualOldOrdinaryStationaryEllCoeff
    push_cast
    rw [←Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    rw [actualOldUncutEllReindex432 _ hell]
    congr 1
    funext z
    apply Finset.sum_congr rfl
    intro b _
    rw [actualOldCenteredFineLiftEndpoint432]
    rfl

theorem actualOldCenteredCoarseE1JRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutC:Paper.Lattice M)(B0:FirstStationaryPotential M)(f:CC C):
    (actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0 f:ℂ)=
      actualOldPhysicalJCurvature432
        (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) row.σout row.cdout row.outRoot
        (fun e=>(actualOrdinaryStationaryF1 B0
          (actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1.1),e.1.2,e.2):ℂ)) f:=by
  unfold actualOldUncutCenteredFlatCoarseLinear432 actualOldPhysicalJCurvature432
  by_cases h:f.2.1=0
  · simp [h]
  · simp [h,actualOldUncutFlatCoarseEll432,Matrix.mulVec,dotProduct,Complex.ofReal_sum,
      Complex.ofReal_mul]

end
end Step17Source.Occupied.Marked
