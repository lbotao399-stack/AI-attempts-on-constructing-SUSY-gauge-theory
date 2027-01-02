import ActualCorrectedPositiveEntryDominanceJan02
import ActualOldHistoryPhysicalAPColorPrice432
import ActualOldHistoryBandCommonPathEnvelope432

/-! Actual fixed-history numerical entry bounds from physical
SU2 transporter and capped error, then the true signed full
path grammar. No uniform absolute path sum from a single bound.
Source-only pending native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
local notation "T"=>actualOldHistoryBandTransportBank432 hs U cut r stride a
local notation "E"=>actualOldHistoryBandErrorBank432 hs U cut η K r stride a
local notation "Tprice"=>actualHistoryBandTransportEntryEnvelopeJan02 hs U cut r stride a
local notation "Eprice"=>actualHistoryBandErrorEntryEnvelopeJan02 hs U cut η K r stride a
local notation "uT"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 T Tprice)
local notation "uE"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 E Eprice)

theorem actualHistoryTransportEntryDomJan02 :
    ActualEntryDominatesJan02 uT:=by
  intro i j p c d
  by_cases hp:actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)=j.1
  · simp only [actualHistoryBandTransportEntryEnvelopeJan02,actualOldHistoryBandTransportBank432,
      actualOldHistoryBandBlockCoeff432,hp,if_true,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,
      Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      Equiv.refl_apply]
    rw [actualOldHistoryPaperAPNorm432 cut i.1 (actualOccupiedOrderedRoute p.1 p.2),mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (actualOldHistoryPaperTransportEntryNorm432 U i.1
        (actualOccupiedOrderedRoute p.1 p.2) c d)
  · simp [actualHistoryBandTransportEntryEnvelopeJan02,actualOldHistoryBandTransportBank432,
      actualOldHistoryBandBlockCoeff432,hp]

theorem actualHistoryErrorEntryDomJan02(hη:0<η)(hK:0<K) :
    ActualEntryDominatesJan02 uE:=by
  intro i j p c d
  by_cases hp:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1
  · have hb:=actualOldHistoryBandCappedEntryBound432 U i.1 η K hη hK p.1 c d
    simp only [actualHistoryBandErrorEntryEnvelopeJan02,actualOldHistoryBandErrorBank432,
      actualOldHistoryBandErrorCoeff432,hp,if_true,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,
      norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),Equiv.refl_apply]
    rw [actualOldHistoryPaperAPNorm432 cut i.1 (actualBandJoinedRoute p.1),mul_one]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · simp [actualHistoryBandErrorEntryEnvelopeJan02,actualOldHistoryBandErrorBank432,
      actualOldHistoryBandErrorCoeff432,hp]

theorem actualHistoryTransportPriceNonnegativeJan02 :
    ActualEntryNonnegativeJan02 Tprice:=by
  intro i j p c d
  by_cases hp:actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)=j.1
  · exact ⟨_,by positivity,by simp [actualHistoryBandTransportEntryEnvelopeJan02,hp]⟩
  · exact ⟨0,by norm_num,by simp [actualHistoryBandTransportEntryEnvelopeJan02,hp]⟩

theorem actualHistoryErrorPriceNonnegativeJan02(hη:0<η)(hK:0<K) :
    ActualEntryNonnegativeJan02 Eprice:=by
  intro i j p c d
  by_cases hp:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1
  · exact ⟨_,by positivity,by simp [actualHistoryBandErrorEntryEnvelopeJan02,hp]⟩
  · exact ⟨0,by norm_num,by simp [actualHistoryBandErrorEntryEnvelopeJan02,hp]⟩

theorem actualHistoryUnsymSignEntryDomJan02(hη:0<η)(hK:0<K):
    ActualEntryDominatesJan02 (actualHistoryUnsymSignEnvelopeIsoJan02 hs U cut η K r stride a):=by
  exact actualEntryDomMulJan02 uT
    (ActualOldColorPathLiftIso432.series uE.pow actualBandBinomialCoefficient
      (fun n=>(‖actualBandBinomialCoefficient n‖:ℂ)))
    (actualHistoryTransportEntryDomJan02 hs U cut r stride a)
    (actualEntryDomSeriesJan02 uE.pow
      (fun n=>actualEntryDomPowJan02 uE
        (actualHistoryErrorEntryDomJan02 hs U cut η K r stride a hη hK)
        (actualHistoryErrorPriceNonnegativeJan02 hs U cut η K r stride a hη hK) n)
      actualBandBinomialCoefficient)
    (actualHistoryTransportPriceNonnegativeJan02 hs U cut r stride a)
    (actualEntryNonnegativeSeriesJan02
      (fun n=>actualEntryNonnegativePowJan02
        (actualHistoryErrorPriceNonnegativeJan02 hs U cut η K r stride a hη hK) n)
      actualBandBinomialCoefficient)

theorem actualHistorySignedSignEntryDomJan02(hη:0<η)(hK:0<K)(h:ActualStationaryHChannel):
    ActualEntryDominatesJan02
      (actualHistorySignedSignEnvelopeIsoJan02 hs U cut η K r stride a h) := by
  let u:=actualHistoryUnsymSignEnvelopeIsoJan02 hs
    (actualStationaryHPullField h 0 U) (actualOldSignedPhysicalPulledCut432 h 0 cut) η K
    (r∘actualStationaryHPositiveRead h 0) stride a
  exact actualEntryDomAbsJan02 _
    (actualEntryDomScaleJan02 _ (actualEntryDomSpinSpatialJan02 u
      (actualHistoryUnsymSignEntryDomJan02 hs
        (actualStationaryHPullField h 0 U) (actualOldSignedPhysicalPulledCut432 h 0 cut)
        η K (r∘actualStationaryHPositiveRead h 0) stride a hη hK) h 0) _ _ le_rfl)

theorem actualHistoryAxisSignEntryDomJan02(hη:0<η)(hK:0<K):
    ActualEntryDominatesJan02 (actualHistoryAxisSignEnvelopeIsoJan02 hs U cut η K r stride a):=by
  intro i j p c d
  rcases p with ⟨h,p⟩
  simp only [actualOldHistoryAxisFullSignAverage432,actualHistoryAxisSignEntryEnvelopeJan02,
    actualHistoryAxisSignEnvelopeIsoJan02,Equiv.sigmaCongrRight_apply,Matrix.smul_apply,
    smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (actualHistorySignedSignEntryDomJan02 hs U cut η K r stride a hη hK h i j p c d)
    (norm_nonneg _)

theorem actualHistorySymmetricSignEntryDomJan02(hη:0<η)(hK:0<K):
    ActualEntryDominatesJan02 (actualHistorySymmetricSignEnvelopeIsoJan02 hs U cut η K r stride a):=by
  let u:=actualHistoryAxisSignEnvelopeIsoJan02 hs U cut η K r stride a
  have h:=actualHistoryAxisSignEntryDomJan02 hs U cut η K r stride a hη hK
  exact actualEntryDomAbsJan02 _
    (actualEntryDomSpinRealityAverageJan02 _ (actualEntryDomScaleJan02 _
      (actualEntryDomAddJan02 u u.adj h (actualEntryDomAdjJan02 u h)) _ _ le_rfl))

theorem actualHistoryProjectionEntryDomJan02(hη:0<η)(hK:0<K):
    ActualEntryDominatesJan02 (actualHistoryProjectionEnvelopeIsoJan02 hs U cut η K r stride a):=by
  exact actualEntryDomScaleJan02 _
    (actualEntryDomAddJan02 _ _ (fun _ _ _ _ _=>le_rfl)
      (actualHistorySymmetricSignEntryDomJan02 hs U cut η K r stride a hη hK)) _ _ le_rfl

theorem actualHistoryRegionSignEntryDomJan02(hη:0<η)(hK:0<K):
    ActualEntryDominatesJan02 (actualHistoryRegionSignEnvelopeIsoJan02 hs U cut η K r stride a):=
  actualEntryDomScaleJan02 _
    (actualHistorySymmetricSignEntryDomJan02 hs U cut η K r stride a hη hK) _ _ le_rfl

end
end Step17Source.Occupied.Marked
