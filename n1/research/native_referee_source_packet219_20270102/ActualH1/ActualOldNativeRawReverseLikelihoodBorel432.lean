import ActualOldReverseRawPredictorBondMeasurable432
import ActualOldNativeRawReverseLikelihood432
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

def rawSitePattern432(y:Site m)(U:Config n):Bool×(TagA→Bool):=by
  classical
  exact (decide (rawSiteOK432 G U y),fun a=>decide (rawSiteEligible432 G U y a))

theorem rawSitePatternFiberMeasurable432(y:Site m)(p:Bool×(TagA→Bool)):
    MeasurableSet {U:Config n|rawSitePattern432 G y U=p}:=by
  classical
  have hS:MeasurableSet {U:Config n|rawSiteOK432 G U y}:=(rawSiteOKOpen432 G y).measurableSet
  have hE:∀a:TagA,MeasurableSet {U:Config n|rawSiteEligible432 G U y a}:=
    fun a=>(rawSiteEligibleClosed432 G y a).measurableSet
  have hB:Measurable (fun U:Config n=>decide (rawSiteOK432 G U y)):=by
    have he:(fun U:Config n=>decide (rawSiteOK432 G U y))=
      Set.piecewise {U:Config n|rawSiteOK432 G U y} (fun _=>true) (fun _=>false):=by
      funext U
      by_cases h:rawSiteOK432 G U y <;> simp [Set.piecewise,h]
    rw [he]
    exact measurable_const.piecewise hS measurable_const
  have hElig:∀a:TagA,Measurable (fun U:Config n=>decide (rawSiteEligible432 G U y a)):=by
    intro a
    have he:(fun U:Config n=>decide (rawSiteEligible432 G U y a))=
      Set.piecewise {U:Config n|rawSiteEligible432 G U y a} (fun _=>true) (fun _=>false):=by
      funext U
      by_cases h:rawSiteEligible432 G U y a <;> simp [Set.piecewise,h]
    rw [he]
    exact measurable_const.piecewise (hE a) measurable_const
  have hp:Measurable (rawSitePattern432 G y):=hB.prodMk (measurable_pi_lambda _ hElig)
  exact hp (measurableSet_singleton p)

theorem rawSitePatternWeightNativeEq432(y:Site m)(a:Site m→TagA)(U V:Config n)
    (h:rawSitePattern432 G y U=rawSitePattern432 G y V):
    actualOldNativeRawSiteRelativeLikelihood432 G U a y=
    actualOldNativeRawSiteRelativeLikelihood432 G V a y:=by
  classical
  have hOK:rawSiteOK432 G U y ↔ rawSiteOK432 G V y:=by
    have h1:=congrArg Prod.fst h
    simpa [rawSitePattern432] using h1
  have hE:∀a',rawSiteEligible432 G U y a' ↔ rawSiteEligible432 G V y a':=by
    intro a'
    have h2:=congrFun (congrArg Prod.snd h) a'
    simpa [rawSitePattern432] using h2
  have hF:(Finset.univ.filter (rawSiteEligible432 G U y))=
      (Finset.univ.filter (rawSiteEligible432 G V y)):=by
    ext a'
    simp [hE a']
  unfold actualOldNativeRawSiteRelativeLikelihood432 actualOldNativeRawSiteBranchWeight432
  by_cases hS:rawSiteOK432 G U y
  · simp [hS,hOK.mp hS]
  · have hS':¬rawSiteOK432 G V y:=fun hV=>hS (hOK.mpr hV)
    by_cases hA:rawSiteEligible432 G U y (a y)
    · simp [hS,hS',hA,(hE (a y)).mp hA,hF]
    · have hA':¬rawSiteEligible432 G V y (a y):=fun hV=>hA ((hE (a y)).mpr hV)
      simp [hS,hS',hA,hA']

theorem rawNativeSiteLikelihoodMeasurable432(y:Site m)(a:Site m→TagA):
    Measurable (fun U:Config n=>actualOldNativeRawSiteRelativeLikelihood432 G U a y):=by
  classical
  let w:=fun U:Config n=>actualOldNativeRawSiteRelativeLikelihood432 G U a y
  let c:=fun p:Bool×(TagA→Bool)=>
    if h:∃U:Config n,rawSitePattern432 G y U=p then w (Classical.choose h) else 0
  have hc:∀U:Config n,c (rawSitePattern432 G y U)=w U:=by
    intro U
    have h:∃V:Config n,rawSitePattern432 G y V=rawSitePattern432 G y U:=⟨U,rfl⟩
    simp only [c,dif_pos h]
    exact rawSitePatternWeightNativeEq432 G y a _ U (Classical.choose_spec h)
  have he:w=fun U=>∑p:Bool×(TagA→Bool),if rawSitePattern432 G y U=p then c p else 0:=by
    funext U
    simp [hc]
  change Measurable w
  rw [he]
  apply Finset.measurable_fun_sum _
  intro p _
  exact measurable_const.piecewise (rawSitePatternFiberMeasurable432 G y p) measurable_const

variable (hUnique:∀(y:Site m)(U:Config n),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

include hUnique in
theorem rawNativeBondLikelihoodMeasurable432(a:Site m→TagA)(e:Link m)(b:Link m→TagB):
    Measurable (fun U:Config n=>actualOldNativeRawBondRelativeLikelihood432 G U a b e):=by
  classical
  unfold actualOldNativeRawBondRelativeLikelihood432 actualOldNativeRawBondBranchWeight432
  apply measurable_const.mul
  exact measurable_const.piecewise (rawBondOKMeasurableSet432 G hUnique a e) measurable_const

include hUnique in
theorem actualOldNativeRawReverseLikelihoodBorel432(a:Site m→TagA)(b:Link m→TagB)
    (l:Site m×Option (Fin 4)):
    Measurable (fun U:Config n=>actualOldNativeRawReverseLikelihood432 G U a b l):=by
  rcases l with ⟨l,k⟩
  cases k with
  | none=>exact rawNativeSiteLikelihoodMeasurable432 G l a
  | some μ=>exact rawNativeBondLikelihoodMeasurable432 G hUnique a (l,μ) b
#print axioms actualOldNativeRawReverseLikelihoodBorel432
end
end XuGap.ActualOldReverseRawTaggedPredictor432
