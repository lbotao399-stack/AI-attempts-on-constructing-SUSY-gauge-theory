import ActualOldReverseRawPredictorBondMeasurable432
import ActualOldReverseRawPredictorCompleteRead432

/-! Exact Borel actual H1 likelihood using original full
finite predicate pattern, with denominator retained.
Proof-only representatives of NONEMPTY pattern sets
are used for a constant value, never a new physical tag
draw, new chart, or replaced law. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open Set scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

def rawSitePattern432(y:Site m)(U:Config n):Bool×(TagA→Bool):=by
  classical
  exact (decide (rawSiteOK432 G U y),fun a=>decide (rawSiteEligible432 G U y a))

theorem rawSitePatternFiberMeasurable432(y:Site m)(p:Bool×(TagA→Bool)):
    MeasurableSet {U:Config n|rawSitePattern432 G y U=p}:=by
  classical
  let S:={U:Config n|rawSiteOK432 G U y}
  let E:=fun a:TagA=>{U:Config n|rawSiteEligible432 G U y a}
  have hS:MeasurableSet S:=(rawSiteOKOpen432 G y).measurableSet
  have hE:∀a,MeasurableSet (E a):=fun a=>(rawSiteEligibleClosed432 G y a).measurableSet
  have he:{U:Config n|rawSitePattern432 G y U=p}=
      (if p.1 then S else Sᶜ)∩(⋂a:TagA,if p.2 a then E a else (E a)ᶜ):=by
    ext U
    simp only [rawSitePattern432,Prod.mk.injEq,funext_iff,mem_setOf_eq,mem_inter_iff,mem_iInter]
    cases hp:p.1 <;> simp [hp,S,E]
    all_goals
      constructor
      · rintro ⟨h1,h2⟩
        refine ⟨h1,fun a=>?_⟩
        have hh:=h2 a
        cases ha:p.2 a <;> simpa [ha] using hh
      · rintro ⟨h1,h2⟩
        refine ⟨h1,fun a=>?_⟩
        have hh:=h2 a
        cases ha:p.2 a <;> simpa [ha] using hh
  rw [he]
  apply MeasurableSet.inter
  · split <;> simp_all
  · apply MeasurableSet.iInter;intro a
    split
    · exact hE a
    · exact (hE a).compl

theorem rawSitePatternWeightEq432(y:Site m)(a:TagA)(U V:Config n)
    (h:rawSitePattern432 G y U=rawSitePattern432 G y V):
    actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
      (fun (_:Unit)=>rawSiteEligible432 G) () U y a=
    actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
      (fun (_:Unit)=>rawSiteEligible432 G) () V y a:=by
  classical
  apply actualOldSiteRelativeLikelihood_read_eq432
  · have h1:=congrArg Prod.fst h
    simpa [rawSitePattern432] using h1
  · intro a'
    have h2:=congrFun (congrArg Prod.snd h) a'
    simpa [rawSitePattern432] using h2

theorem rawSiteLikelihoodMeasurable432(y:Site m)(a:TagA):
    Measurable (fun U:Config n=>
      actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
        (fun (_:Unit)=>rawSiteEligible432 G) () U y a):=by
  classical
  let w:=fun U:Config n=>actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
        (fun (_:Unit)=>rawSiteEligible432 G) () U y a
  let c:=fun p:Bool×(TagA→Bool)=>
    if h:∃U:Config n,rawSitePattern432 G y U=p then w (Classical.choose h) else 0
  have hc:∀U:Config n,c (rawSitePattern432 G y U)=w U:=by
    intro U
    have h:∃V:Config n,rawSitePattern432 G y V=rawSitePattern432 G y U:=⟨U,rfl⟩
    simp only [c,dif_pos h]
    exact rawSitePatternWeightEq432 G y a _ U (Classical.choose_spec h)
  have he:w=fun U=>∑p:Bool×(TagA→Bool),if rawSitePattern432 G y U=p then c p else 0:=by
    funext U
    simp [hc]
  rw [show (fun U:Config n=>actualOldSiteRelativeLikelihood432 (fun (_:Unit)=>rawSiteOK432 G)
        (fun (_:Unit)=>rawSiteEligible432 G) () U y a)=w from rfl,he]
  apply Finset.measurable_sum _;intro p _
  exact measurable_const.piecewise (rawSitePatternFiberMeasurable432 G y p) measurable_const

variable (hUnique:∀(y:Site m)(U:Config n),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

include hUnique in
theorem rawBondLikelihoodMeasurable432(a:Site m→TagA)(e:Link m)(b:TagB):
    Measurable (fun U:Config n=>
      actualOldBondRelativeLikelihood432 JN (fun (_:Unit)=>rawBondOK432 G)
        G.decode () U a e b):=by
  classical
  unfold actualOldBondRelativeLikelihood432 actualOldBondBranchWeight432
  apply measurable_const.mul
  exact measurable_const.piecewise (rawBondOKMeasurableSet432 G hUnique a e) measurable_const

include hUnique in
theorem rawReverseLikelihoodMeasurable432(a:Site m→TagA)(b:Link m→TagB)
    (l:ActualOldReverseLikelihoodKey432 m):
    Measurable (fun U:Config n=>rawReverseLikelihood432 G U a b l):=by
  rcases l with ⟨l,k⟩
  cases k with
  | none=>exact rawSiteLikelihoodMeasurable432 G _ _
  | some μ=>exact rawBondLikelihoodMeasurable432 G hUnique a _ _

end
end XuGap.ActualOldReverseRawTaggedPredictor432
