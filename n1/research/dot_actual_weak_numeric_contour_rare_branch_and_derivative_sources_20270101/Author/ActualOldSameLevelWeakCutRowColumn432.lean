import ActualOldSameLevelWeakCutDifference432

/-! Actual same-level physical row/column deviation from full
uncut flat, with complete omitted lifts and one incidence per
lift. Original local weak paths only, no weak global field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851
noncomputable section
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]{A D:Type}[Fintype A][Fintype D]
variable (sym:FlatSymbol A D)(U:Config n)(R r:ℕ)(hr:r≤R)(δ:ℝ)(hδ:0≤δ)
variable (hAbs:∀a b,Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient sym z a b|))
variable (hW:∀a b,Summable (actualOldSameLevelDiffWeight432 sym a b r δ))

private theorem actualOldSameLevelEndpointWeightSummable432(a:A)(b:D)(x y:Site n):
    Summable (fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then
      actualOldSameLevelDiffWeight432 sym a b r δ z else 0):=by
  apply Summable.of_norm_bounded (hW a b)
  intro z
  by_cases h:endSigned x (canonicalRoute z)=y <;>
    simp [h,Real.norm_eq_abs,abs_of_nonneg (actualOldSameLevelDiffWeightNonneg432 sym a b r δ hδ z)]

theorem actualOldSameLevelWeakCutRow432(x:Site n)(a:A)(ca:Fin 3)
    (hWeak:∀z:LiftVector,(canonicalRoute z).length≤r→
      ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ):
    (∑y:Site n,∑b:D,∑cb:Fin 3,
      |actualCanonicalGaugeCoefficient sym U R x y a b ca cb-
        actualOldUncutFlatCanonical432 sym x y a b ca cb|)≤
      3*(∑b:D,∑'z:LiftVector,actualOldSameLevelDiffWeight432 sym a b r δ z):=by
  classical
  calc
    _≤∑y:Site n,∑b:D,∑cb:Fin 3,∑'z:LiftVector,
      if endSigned x (canonicalRoute z)=y then actualOldSameLevelDiffWeight432 sym a b r δ z else 0:=
      Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum
        (fun cb _=>actualOldCanonicalWeakCutDiffEntry432 sym U R r hr x y a b ca cb δ hδ
          (fun z hz _=>hWeak z hz) (hAbs a b) (hW a b))))
    _=3*(∑b:D,∑y:Site n,∑'z:LiftVector,
      if endSigned x (canonicalRoute z)=y then actualOldSameLevelDiffWeight432 sym a b r δ z else 0):=by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [←Finset.mul_sum]
    _=_:=by
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [←tsum_sum (fun y _=>actualOldSameLevelEndpointWeightSummable432 sym r δ hδ hW a b x y)]
      congr 1
      funext z
      simp [Finset.sum_ite_eq',Finset.mem_univ]

theorem actualOldSameLevelWeakCutCol432(y:Site n)(b:D)(cb:Fin 3)
    (hWeak:∀x:Site n,∀z:LiftVector,(canonicalRoute z).length≤r→endSigned x (canonicalRoute z)=y→
      ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ):
    (∑x:Site n,∑a:A,∑ca:Fin 3,
      |actualCanonicalGaugeCoefficient sym U R x y a b ca cb-
        actualOldUncutFlatCanonical432 sym x y a b ca cb|)≤
      3*(∑a:A,∑'z:LiftVector,actualOldSameLevelDiffWeight432 sym a b r δ z):=by
  classical
  calc
    _≤∑x:Site n,∑a:A,∑ca:Fin 3,∑'z:LiftVector,
      if endSigned x (canonicalRoute z)=y then actualOldSameLevelDiffWeight432 sym a b r δ z else 0:=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun a _=>Finset.sum_le_sum
        (fun ca _=>actualOldCanonicalWeakCutDiffEntry432 sym U R r hr x y a b ca cb δ hδ
          (hWeak x) (hAbs a b) (hW a b))))
    _=3*(∑a:A,∑x:Site n,∑'z:LiftVector,
      if endSigned x (canonicalRoute z)=y then actualOldSameLevelDiffWeight432 sym a b r δ z else 0):=by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      rw [Finset.sum_comm,←Finset.mul_sum]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro a _
      rw [←tsum_sum (fun x _=>actualOldSameLevelEndpointWeightSummable432 sym r δ hδ hW a b x y)]
      apply tsum_le_tsum (fun z=>?_) (summable_sum (fun x _=>
        actualOldSameLevelEndpointWeightSummable432 sym r δ hδ hW a b x y)) (hW a b)
      let X:=Finset.univ.filter (fun x:Site n=>endSigned x (canonicalRoute z)=y)
      have hX:X.card≤1:=by
        apply Finset.card_le_one.mpr
        intro x hx x' hx'
        exact actualOldEndpointPathInjective432 (canonicalRoute z)
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm)
      rw [←Finset.sum_filter]
      change (∑x∈X,actualOldSameLevelDiffWeight432 sym a b r δ z)≤_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hX)
        (actualOldSameLevelDiffWeightNonneg432 sym a b r δ hδ z)).trans_eq (one_mul _)

end
end Step17Source.Occupied.Marked
