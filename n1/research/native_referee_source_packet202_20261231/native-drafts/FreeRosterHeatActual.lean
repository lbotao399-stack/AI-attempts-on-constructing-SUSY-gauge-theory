import FreeRosterMoment
import FreeInsertionBoundAssembly

/-! Glue the literal mode weight to the literal finite continuous
annihilation map. The remaining measure-theory obligations are
spelled out on this exact amplitude, not on an assumed field operator. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LinearJets.RadialGaussian
open FreeEnergyChoicesLite

structure ActualAnnIntegrability : Prop where
  valid : ∀ l:List Factor,∀ star:Bool,∀x:E4,∀β>0,
    ∀ n(c:Fin n→ℂ)(F:Fin n→Wd),(∀i,Positive(F i))→∀r s,
    let m:=(evenRoster l).length
    let k:=(oddRoster l).length
    let U:=rosterMode l x star
    let A:=combinedAmp c F(m+r)(k+s)
    sectorNormSym A ∧
    (∀ᵐ p ∂sectorMeasure r s,‖annihilateHeat β U A p‖^2≤
      removalMoment β U*(∫ q,weightedRemaining β A q p∂sectorMeasure m k)) ∧
    AEStronglyMeasurable(annihilateHeat β U A)(sectorMeasure r s) ∧
    Integrable(fun p=>‖annihilateHeat β U A p‖^2)(sectorMeasure r s) ∧
    Integrable(fun z=>‖A z‖^2)(sectorMeasure(m+r)(k+s)) ∧
    (∀f∈chosen m(m+r),∀g∈chosen k(k+s),
      Integrable(selectedWeighted β A f g)(sectorMeasure(m+r)(k+s))) ∧
    Integrable(fun z:Sector r s×Sector m k=>weightedRemaining β A z.2 z.1)
      ((sectorMeasure r s).prod(sectorMeasure m k))

theorem actual_roster_heat (H:ActualAnnIntegrability):ActualRosterHeatBound:=by
  intro l star
  refine ⟨rosterConst l,rosterConst_nonneg l,?_⟩
  intro x β hβ n c F hF r s
  dsimp only
  obtain⟨hSym,hP,hMeas,hAm,hAn,hInt,hW⟩:=H.valid l star x β hβ n c F hF r s
  have hU:0≤removalMoment β(rosterMode l x star):=integral_nonneg(fun q=>by
    unfold removalWeight momentumProduct
    positivity)
  have b:=annihilate_sector_bound β hβ (rosterMode l x star) _ hSym hP hU hAm hAn hInt hW
  apply b.trans
  rw[←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right(removal_weight_engineering β hβ l x star)
    (sectorNormSq_nonneg _ _ _)

theorem actual_roster_regularity(H:ActualAnnIntegrability):ActualAnnihilatedRegularity:=by
  intro l star x β hβ n c F hF r s
  obtain⟨_,_,hm,hi,_,_,_⟩:=H.valid l star x β hβ n c F hF r s
  exact ⟨hm,hi⟩

theorem literal_operatorBound_of_finite_insertion(o:Ops)(h:OpenAmplitudeSource o)
    (H:ActualAnnIntegrability)(I:ActualInsertionIdentity o):OperatorBound SLabels o:=
  actual_operator_bound_from_insertion o h I
    (normal_term_of_roster o h (actual_roster_heat H)(actual_roster_regularity H))

#print axioms LinearJets.RadialGaussian.actual_roster_heat
#print axioms LinearJets.RadialGaussian.literal_operatorBound_of_finite_insertion
end LinearJets.RadialGaussian
