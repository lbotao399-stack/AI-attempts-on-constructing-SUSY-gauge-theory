import ActualOldRawPhysicalTagWeightMove432

/-! Exact actual old raw selected SITE frame transport:
same true complete path and order reindex, root-normalized
gauge endpoint relation, strict protected branch uniqueness,
and original axial fallback tag. No independent minimizer
selection or mere equality of optimal costs. Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualFrameRowMinimizer851
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Nonempty Patch][DecidableEq Patch][Fintype Order][Nonempty Order]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box]
 [Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G G':RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U U':Config n)(y y':Site m)(P:Patch≃Patch)(O:Order≃Order)
variable (g:Patch→SU2)
local notation "r"=>G.root y
local notation "r'"=>G'.root y'
variable (hRoot:P r=r')
variable (hPair:∀i j o,rawPair432 G' U' y' (P i) (P j) (O o)=
    g i*rawPair432 G U y i j o*(g j)⁻¹)
variable (hRootPath:∀i o,rawRoot432 G' U' y' (P i) (O o)=
    g r*rawRoot432 G U y i o*(g i)⁻¹)
variable (hδ:G'.δF=G.δF)

def actualOldRawRootedFrameMove432(f:Patch→SU2)(i:Patch):SU2:=
  g r*f(P.symm i)*(g(P.symm i))⁻¹

def actualOldRawRootedFrameMoveEquiv432:(Patch→SU2)≃(Patch→SU2) where
  toFun:=actualOldRawRootedFrameMove432 G y P g
  invFun h i:=(g r)⁻¹*h(P i)*g i
  left_inv f:=by funext i;simp [actualOldRawRootedFrameMove432];group
  right_inv f:=by funext i;simp [actualOldRawRootedFrameMove432];group

theorem actualOldRawRootedFrameMove_read432(f:Patch→SU2)(i:Patch):
    actualOldRawRootedFrameMove432 G y P g f (P i)=g r*f i*(g i)⁻¹:=by
  simp [actualOldRawRootedFrameMove432]

theorem actualOldRawSiteOKMove432:
    rawSiteOK432 G' U' y'↔rawSiteOK432 G U y:=by
  have he:∀i j σ o,
      chord (rawRoot432 G' U' y' (P i) (O σ)*
        rawPair432 G' U' y' (P i) (P j) (O o)*
        (rawRoot432 G' U' y' (P j) (O σ))⁻¹)=
      chord (rawRoot432 G U y i σ*rawPair432 G U y i j o*
        (rawRoot432 G U y j σ)⁻¹):=by
    intro i j σ o
    rw [hRootPath,hPair,hRootPath]
    have hh:(g r*rawRoot432 G U y i σ*(g i)⁻¹)*
        (g i*rawPair432 G U y i j o*(g j)⁻¹)*
        (g r*rawRoot432 G U y j σ*(g j)⁻¹)⁻¹=
      g r*(rawRoot432 G U y i σ*rawPair432 G U y i j o*
        (rawRoot432 G U y j σ)⁻¹)*(g r)⁻¹:=by group
    rw [hh,actualOldRawChordConjugate432]
  constructor
  · intro h i j o σ
    rw [←he i j σ o,←hδ]
    exact h (P i) (P j) (O o) (O σ)
  · intro h i j o σ
    have hh:=h (P.symm i) (P.symm j) (O.symm o) (O.symm σ)
    rw [←he,←hδ] at hh
    simpa using hh

theorem actualOldRawRootedFrameCostMove432(f:Patch→SU2):
    totalCost (rawPair432 G' U' y') (actualOldUniformReference432 Order)
      (actualOldRawRootedFrameMove432 G y P g f)=
    totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) f:=by
  unfold totalCost pairCost
  rw [←P.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [←P.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [←O.sum_comp]
  apply Finset.sum_congr rfl
  intro o _
  rw [actualOldRawRootedFrameMove_read432,actualOldRawRootedFrameMove_read432,hPair]
  have hh:(g r*f i*(g i)⁻¹)*(g i*rawPair432 G U y i j o*(g j)⁻¹)*
      (g r*f j*(g j)⁻¹)⁻¹=
    g r*(f i*rawPair432 G U y i j o*(f j)⁻¹)*(g r)⁻¹:=by group
  rw [hh,actualOldRawChordConjugate432]
  rfl

/-- Genuine actual strict rooted uniqueness on the new GOOD
branch (original threshold/mean-zero Hessian supplier).
No uniqueness required on the fallback. -/
variable (hUnique:rawSiteOK432 G' U' y'→∀f:Patch→SU2,
    f r'=1→(∀h:Patch→SU2,totalCost (rawPair432 G' U' y')
      (actualOldUniformReference432 Order) f≤totalCost (rawPair432 G' U' y')
      (actualOldUniformReference432 Order) h)→f=rawRootedMin432 G' U' y')

theorem actualOldRawRootedMinMove432(h:rawSiteOK432 G' U' y'):
    rawRootedMin432 G' U' y'=
      actualOldRawRootedFrameMove432 G y P g (rawRootedMin432 G U y):=by
  symm
  apply hUnique h
  · rw [←hRoot,actualOldRawRootedFrameMove_read432,rawRootedMinRoot432]
    simp
  · intro f
    let F:=actualOldRawRootedFrameMoveEquiv432 G y P g
    have he:F(F.symm f)=f:=F.apply_symm_apply f
    rw [←he]
    change totalCost _ _ (actualOldRawRootedFrameMove432 G y P g (rawRootedMin432 G U y))≤
      totalCost _ _ (actualOldRawRootedFrameMove432 G y P g (F.symm f))
    rw [actualOldRawRootedFrameCostMove432 G G' U U' y y' P O g hPair,
      actualOldRawRootedFrameCostMove432 G G' U U' y y' P O g hPair]
    exact rawRootedMinCost432 G U y (F.symm f)

variable (EA:TagA≃TagA)(a a':Site m→TagA)
variable (hTag:a' y'=EA(a y))
variable (hAxial:∀k i,rawAxial432 G' U' y' (EA k) (P i)=
    g r*rawAxial432 G U y k i*(g i)⁻¹)

theorem actualOldRawSelectedFrameMove432(i:Patch):
    rawSelectedFrame432 G' U' a' y' (P i)=g r*rawSelectedFrame432 G U a y i*(g i)⁻¹:=by
  classical
  have he:=actualOldRawSiteOKMove432 G G' U U' y y' P O g hPair hRootPath hδ
  by_cases h:rawSiteOK432 G U y
  · have h':rawSiteOK432 G' U' y':=he.mpr h
    rw [rawSelectedFrame432,if_pos h',rawSelectedFrame432,if_pos h,
      actualOldRawRootedMinMove432 G G' U U' y y' P O g hRoot hPair hUnique h',
      actualOldRawRootedFrameMove_read432]
  · have h':¬rawSiteOK432 G' U' y':=fun ht=>h(he.mp ht)
    rw [rawSelectedFrame432,if_neg h',rawSelectedFrame432,if_neg h,hTag,hAxial]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
