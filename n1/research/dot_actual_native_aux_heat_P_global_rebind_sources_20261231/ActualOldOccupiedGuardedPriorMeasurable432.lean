import ActualOldOccupiedPhysicalGuardedPrior432
import ActualOldReverseFrozenJointAffineMeasurable432

/-! Literal actual prior E/K current guard Borel at the SAME
raw field and active radius; no independent numerical prior
or current O scalar. The structural numbered E variant and
true K support/flags remain fixed in this selected component. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 ActualExteriorCoefficientRead851
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Z:Type*}[MeasurableSpace Z]
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldOccupiedIncomingGoodMeasurable432(t:ℝ)(X:Finset (Site N.val)):
    MeasurableSet {U:Config N.val|actualOldOccupiedIncomingGood432 U t X=true}:=by
  classical
  have he:{U:Config N.val|actualOldOccupiedIncomingGood432 U t X=true}=
      ⋂x:X,{U:Config N.val|actualOldIncomingFlagBad432 U t x.val=true}ᶜ:=by
      ext U;simp [actualOldOccupiedIncomingGood432,Bool.not_eq_true]
  rw [he]
  exact MeasurableSet.iInter (fun x=>(actualOldIncomingFlagBadMeasurable432 t x.val).compl)

variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)

theorem actualOldOccupiedUsedNoiseRadiusMeasurable432(e:Link N.val):
    Measurable (fun z:A.used→ℝ=>actualOldOccupiedUsedNoiseRadius432 A z e):=by
  unfold actualOldOccupiedUsedNoiseRadius432
  apply Real.continuous_sqrt.measurable.comp
  apply Finset.measurable_sum _
  intro i _
  by_cases h:(A.w.loc i.val).1=e
  · simp [h];exact (measurable_pi_apply i).pow 2
  · simp [h]

/-- The original whole finite protector product, exact radius
read supplied from the actual same moving own-window chart
(physical a for hard, actual all3 standardized Z for int).
Fixed structural links, no omission of zero factors. -/
theorem actualOldOccupiedProfileProductMeasurable432
    (χ:Link N.val→ℝ→ℝ)(hχ:∀e,Measurable (χ e))
    (rad:Z→Link N.val→ℝ)(hr:∀e,Measurable (fun z=>rad z e))
    (links:Finset (Link N.val)):
    Measurable (fun z=>∏e∈links,χ e (rad z e)):=
  Finset.measurable_prod _ (fun e _=>(hχ e).comp (hr e))

variable {E K Optional Mark:Type}{mult:E→ℕ}
variable [Fintype Mark][LinearOrder Mark][LinearOrder (SignedSlot (Slot N.val))]
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (T:Z→Prior)(R:Z→ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))
variable (variant:Copy→ActualOldOccupiedEVariant432)
variable (hv:∀z c,(R z).variant c=variant c)
variable (hGood:∀c,MeasurableSet {z:Z|(R z).good c=true})
variable (hHard:∀c,Measurable (fun z=>(R z).hardE c))
variable (hInt:∀c,Measurable (fun z=>(R z).intE c))
variable (hOutside:∀k,MeasurableSet {z:Z|(R z).outsideK k=true})
variable (hKHard:∀k,Measurable (fun z=>(R z).hardK k))
variable (hE:∀c J B,Measurable (fun z=>actualOutputCoefficient B ((T z).oldE c J)))
variable (hK:∀k J B,Measurable (fun z=>actualOutputCoefficient B ((T z).oldK k J)))

include hv hGood hHard hInt hE in
theorem actualOldOccupiedGuardedEReadMeasurable432(c:Copy)(J:Finset Mark)
    (B:Finset (SignedSlot (Slot N.val))):
    Measurable (fun z=>actualOutputCoefficient B ((actualOldOccupiedGuardedPrior432 (T z) (R z)).oldE c J)):=by
  have hr:Measurable (fun z=>actualOutputCoefficient B
      (actualOldOccupiedERaw432 (R z).good c (R z).hardE c ((T z).oldE c J))) :=by
    unfold actualOldOccupiedERaw432
    simp only [apply_ite,actualOutputCoefficient_zero,map_smul,smul_eq_mul]
    apply Measurable.ite
    · exact (hGood c).inter (measurableSet_eq (hHard c) measurable_const).compl
    · exact (Complex.continuous_ofReal.measurable.comp (hHard c)).mul (hE c J B)
    · exact measurable_const
  have hp:Measurable (fun z=>actualOutputCoefficient B
      (actualOldOccupiedEPrincipal432 (R z).intE c (R z).hardE c ((T z).oldE c J))) :=by
    unfold actualOldOccupiedEPrincipal432
    simp only [apply_ite,actualOutputCoefficient_zero,map_smul,smul_eq_mul]
    exact Measurable.ite (measurableSet_eq (hInt c) measurable_const) measurable_const
      ((Complex.continuous_ofReal.measurable.comp ((hInt c).mul (hHard c))).mul (hE c J B))
  simp only [actualOldOccupiedGuardedPrior432,hv]
  cases variant c with
  | raw=>exact hr
  | principal=>exact hp
  | companion=>simpa [actualOldOccupiedESelected432,map_sub] using hr.sub hp

include hOutside hKHard hK in
theorem actualOldOccupiedGuardedKReadMeasurable432(k:K)(J:Finset Mark)
    (B:Finset (SignedSlot (Slot N.val))):
    Measurable (fun z=>actualOutputCoefficient B ((actualOldOccupiedGuardedPrior432 (T z) (R z)).oldK k J)):=by
  simp only [actualOldOccupiedGuardedPrior432,apply_ite,actualOutputCoefficient_zero,map_smul,smul_eq_mul]
  apply Measurable.ite
  · exact (hOutside k).inter (measurableSet_eq (hKHard k) measurable_const).compl
  · exact (Complex.continuous_ofReal.measurable.comp (hKHard k)).mul (hK k J B)
  · exact measurable_const

end
end Step17Source.Occupied.Marked
