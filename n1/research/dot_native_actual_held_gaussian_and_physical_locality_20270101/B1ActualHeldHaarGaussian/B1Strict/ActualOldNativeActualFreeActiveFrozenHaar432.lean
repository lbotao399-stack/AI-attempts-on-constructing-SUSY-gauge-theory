import ActualOldNativeRawLocalTreeGaugeMeasure432
import ActualOldNativeActiveLinkCompletion432
import ActualOldNativeGaussianPhysicalCounts432
import Mathlib.MeasureTheory.Integral.Prod
/-! Exact original free Haar coordinates split into original active
and frozen actual stored links, not just their counts. The true
arbitrary-L tree gauge quotient remains the prior actual raw measure.
This split is bare product Haar, no interacting independence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
 MeasureTheory B7ActualOldRelativeGaugeFiber
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance b1FreeActN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1FreeActM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1FreeActMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder)
variable {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag
local notation "Jact"=>NativeActiveLinkSlot432 N M step.L sites r tree
abbrev NativeFrozenLinkSlot432:Type:={e:Link N.val//e∈actualOldNativeFrozenLinks432 N M step.L sites r tree}
local notation "Jfro"=>NativeFrozenLinkSlot432 step hn tag sites r
local notation "Jfree"=>RawLocalFreeEdge432 step hn tag
local instance b1FreeActFin:Fintype Jfree:=Fintype.ofFinite _
local instance b1FreeFroFin:Fintype Jfro:=Fintype.ofFinite _
theorem actualOldNativeActiveFreeRead432(e:Jact):¬tree e.val=true:=by
  have hh:actualActiveLink sites step.L r tree e.val=true:=(Finset.mem_filter.mp e.property).2
  intro he
  simp [actualActiveLink,he] at hh
theorem actualOldNativeFrozenFreeRead432(e:Jfro):¬tree e.val=true:=by
  have hh:actualFrozenLink sites step.L r tree e.val=true:=(Finset.mem_filter.mp e.property).2
  have hf:=actualOldNativeFrozenImpliesNonTree432 N M step.L sites r tree e.val hh
  simp [hf]
theorem actualOldNativeFreeFrozenOfNotActive432(e:Jfree)
    (he:e.val∉actualOldNativeActiveLinks432 N M step.L sites r tree):
    e.val∈actualOldNativeFrozenLinks432 N M step.L sites r tree:=by
  have hp:=actualOldNativePhysicalLinksPartition432 N M step.L sites r tree
  have hf:e.val∈actualOldNativeNonTreeLinks432 N tree:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_false_of_not_eq_true e.property⟩
  rw [←hp.2,Finset.mem_union] at hf
  exact hf.resolve_left he

def actualOldNativeActiveFrozenFreeEquiv432:Jact⊕Jfro≃Jfree where
  toFun:=fun e=>match e with
    | .inl e=>⟨e.val,actualOldNativeActiveFreeRead432 step hn tag sites r e⟩
    | .inr e=>⟨e.val,actualOldNativeFrozenFreeRead432 step hn tag sites r e⟩
  invFun:=fun e=>
    if h:e.val∈actualOldNativeActiveLinks432 N M step.L sites r tree then .inl ⟨e.val,h⟩
    else .inr ⟨e.val,actualOldNativeFreeFrozenOfNotActive432 step hn tag sites r e h⟩
  left_inv:=by
    classical
    intro e
    cases e with
    | inl e=>
      simp only [dif_pos e.property]
    | inr e=>
      have hn:e.val∉actualOldNativeActiveLinks432 N M step.L sites r tree:=fun h=>
        (Finset.disjoint_left.mp (actualOldNativePhysicalLinksPartition432 N M step.L sites r tree).1) h e.property
      simp only [dif_neg hn]
  right_inv:=by
    classical
    intro e
    dsimp only
    by_cases h:e.val∈actualOldNativeActiveLinks432 N M step.L sites r tree
    · rw [dif_pos h]
    · rw [dif_neg h]

def actualOldNativeFreeActiveFrozenCoordinates432:
    (Jfree→SU2)≃ᵐ (Jact→SU2)×(Jfro→SU2):=
  (MeasurableEquiv.piCongrLeft (fun _:Jfree=>SU2)
    (actualOldNativeActiveFrozenFreeEquiv432 step hn tag sites r)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _:Jact⊕Jfro=>SU2))
theorem actualOldNativeFreeActiveFrozenHaar432:
    MeasurePreserving (actualOldNativeFreeActiveFrozenCoordinates432 step hn tag sites r)
      (actualOldRawLocalFreeMeasure432 step hn tag)
      ((Measure.pi (fun _:Jact=>gaugeHaar)).prod (Measure.pi (fun _:Jfro=>gaugeHaar))):=by
  have h0:=(measurePreserving_piCongrLeft (fun _:Jfree=>gaugeHaar)
    (actualOldNativeActiveFrozenFreeEquiv432 step hn tag sites r)).symm
    (MeasurableEquiv.piCongrLeft (fun _:Jfree=>SU2)
      (actualOldNativeActiveFrozenFreeEquiv432 step hn tag sites r))
  have h1:=measurePreserving_sumPiEquivProdPi (fun _:Jact⊕Jfro=>gaugeHaar)
  exact h1.comp h0
theorem actualOldNativeFreeActiveCoordinate432(U:Jfree→SU2)(e:Jact):
    (actualOldNativeFreeActiveFrozenCoordinates432 step hn tag sites r U).1 e=
      U ⟨e.val,actualOldNativeActiveFreeRead432 step hn tag sites r e⟩:=rfl
theorem actualOldNativeFreeFrozenCoordinate432(U:Jfree→SU2)(e:Jfro):
    (actualOldNativeFreeActiveFrozenCoordinates432 step hn tag sites r U).2 e=
      U ⟨e.val,actualOldNativeFrozenFreeRead432 step hn tag sites r e⟩:=rfl
def actualOldNativeFrozenFill432(Ufro:Jfro→SU2):Config N.val:=
  fun e=>if h:e∈actualOldNativeFrozenLinks432 N M step.L sites r tree then Ufro ⟨e,h⟩ else 1

/-- The same free reduced field is exactly the literal fixed frozen /
active completion used by B1, with the actual copied V=tree1 on the
remaining true local tree links. -/
theorem actualOldNativeFreeActiveFrozenField432(hPeriod:1<M.val)(V:Config M.val)(U:Jfree→SU2):
    actualOldRawLocalFillFree432 step hn tag U=
      actualOldNativeActiveLinkCompletion432 N M step.L sites r tree (centeredReplica step.L V)
        (actualOldNativeFrozenFill432 step hn tag sites r (actualOldNativeFreeActiveFrozenCoordinates432 step hn tag sites r U).2)
        (actualOldNativeFreeActiveFrozenCoordinates432 step hn tag sites r U).1:=by
  classical
  funext e
  by_cases ha:e∈actualOldNativeActiveLinks432 N M step.L sites r tree
  · let k:Jact:=⟨e,ha⟩
    rw [actualOldNativeActiveLinkCompletion432,dif_pos ha,actualOldRawLocalFillFree432,dif_pos (actualOldNativeActiveFreeRead432 step hn tag sites r k)]
    exact (actualOldNativeFreeActiveCoordinate432 step hn tag sites r U k).symm
  · rw [actualOldNativeActiveLinkCompletion432,dif_neg ha]
    by_cases hf:actualFrozenLink sites step.L r tree e=true
    · have hf':e∈actualOldNativeFrozenLinks432 N M step.L sites r tree:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
      let k:Jfro:=⟨e,hf'⟩
      rw [if_pos hf,actualOldNativeFrozenFill432,dif_pos hf',
        actualOldRawLocalFillFree432,dif_pos (actualOldNativeFrozenFreeRead432 step hn tag sites r k)]
      exact (actualOldNativeFreeFrozenCoordinate432 step hn tag sites r U k).symm
    · have ht:tree e=true:=by
        by_contra h
        have hfr:=actualOldNativeFreeFrozenOfNotActive432 step hn tag sites r ⟨e,h⟩ ha
        exact hf (Finset.mem_filter.mp hfr).2
      rw [if_neg hf,actualOldRawLocalFillFree432,dif_neg (not_not_intro ht)]
      exact (actualOldRawLocalTreeReplicaOne432 step hn hPeriod tag V e ht).symm

theorem actualOldNativeFreeActiveFrozenIntegral432
    {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (hPeriod:1<M.val)(V:Config M.val)(F:Config N.val→E):
    let fp:=fun p:(Jact→SU2)×(Jfro→SU2)=>
      F (actualOldNativeActiveLinkCompletion432 N M step.L sites r tree (centeredReplica step.L V)
        (actualOldNativeFrozenFill432 step hn tag sites r p.2) p.1)
    (∫ U,F (actualOldRawLocalFillFree432 step hn tag U) ∂actualOldRawLocalFreeMeasure432 step hn tag)=
      ∫ p,fp p ∂((Measure.pi (fun _:Jact=>gaugeHaar)).prod (Measure.pi (fun _:Jfro=>gaugeHaar))):=by
  intro fp
  let e:=actualOldNativeFreeActiveFrozenCoordinates432 step hn tag sites r
  calc
    _=∫ U,fp (e U) ∂actualOldRawLocalFreeMeasure432 step hn tag:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun U=>congrArg F
        (actualOldNativeFreeActiveFrozenField432 step hn tag sites r hPeriod V U))
    _=_:=(actualOldNativeFreeActiveFrozenHaar432 step hn tag sites r).integral_comp e.measurableEmbedding fp

theorem actualOldNativeFreeFrozenOuterIntegral432
    {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (hPeriod:1<M.val)(V:Config M.val)(F:Config N.val→E)
    (hI:Integrable (fun p:(Jact→SU2)×(Jfro→SU2)=>
      F (actualOldNativeActiveLinkCompletion432 N M step.L sites r tree (centeredReplica step.L V)
        (actualOldNativeFrozenFill432 step hn tag sites r p.2) p.1))
      ((Measure.pi (fun _:Jact=>gaugeHaar)).prod (Measure.pi (fun _:Jfro=>gaugeHaar)))):
    (∫ U,F (actualOldRawLocalFillFree432 step hn tag U) ∂actualOldRawLocalFreeMeasure432 step hn tag)=
      ∫ Uf:Jfro→SU2,∫ Ua:Jact→SU2,F (actualOldNativeActiveLinkCompletion432 N M step.L sites r tree
        (centeredReplica step.L V) (actualOldNativeFrozenFill432 step hn tag sites r Uf) Ua)
          ∂Measure.pi (fun _:Jact=>gaugeHaar) ∂Measure.pi (fun _:Jfro=>gaugeHaar):=by
  rw [actualOldNativeFreeActiveFrozenIntegral432 step hn tag sites r hPeriod V F]
  exact integral_prod_symm _ hI

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeActiveFrozenHaar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeActiveCoordinate432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeFrozenCoordinate432

#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeActiveFrozenField432

#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeActiveFrozenIntegral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeFrozenOuterIntegral432
