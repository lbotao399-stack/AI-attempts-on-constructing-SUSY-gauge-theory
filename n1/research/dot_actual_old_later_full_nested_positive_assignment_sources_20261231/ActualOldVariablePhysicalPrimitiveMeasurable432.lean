import ActualOldVariableMPrimitiveReadAgreement432
import Paper.Haar

/-! Actual original fixed physical variable-m primitive
path Borel numerical read. The prior physical link values
are the same actual held raw X, Vs or coarse replica field.
No numerical-zero deletion or chart-dependent label type. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {Z:Type}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))

theorem actualOccupiedPaperTransport_measurable432
    (x:Paper.Lattice N)(p:List Step):
    Measurable (fun z=>actualOccupiedPaperTransport (U z) x p):=by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons s p ih=>
    cases s with
    | inl i=>exact (hU (x,i)).mul (ih (actualOccupiedPaperEnd x (Sum.inl i)))
    | inr i=>exact (hU (x-Paper.unitStep i,i)).inv.mul
        (ih (actualOccupiedPaperEnd x (Sum.inr i)))

theorem actualPaperAdjointEntry_measurable432
    (V:Z→Paper.SU2)(hV:Measurable V)(a b:Fin 3):
    Measurable (fun z=>Paper.adjoint (V z) a b):=by
  have hval:Measurable (fun z=>(V z).val):=continuous_subtype_val.measurable.comp hV
  unfold Paper.adjoint
  simp only [Matrix.of_apply,Matrix.trace,Matrix.mul_apply,Matrix.star_apply]
  fun_prop

theorem actualOccupiedTransportAdjointEntry_measurable432
    (x:Paper.Lattice N)(p:List Step)(a b:Fin 3):
    Measurable (fun z=>Paper.adjoint (actualOccupiedPaperTransport (U z) x p) a b):=
  actualPaperAdjointEntry_measurable432 _
    (actualOccupiedPaperTransport_measurable432 U hU x p) a b

theorem actualBandColorDifferenceEntry_measurable432
    (x:Paper.Lattice N)(p:ActualOccupiedTwoBandPaths)(a b:Fin 3):
    Measurable (fun z=>actualBandColorDifference (U z) x p a b):=
  (actualOccupiedTransportAdjointEntry_measurable432 U hU x (actualBandJoinedRoute p) a b).sub
    (actualOccupiedTransportAdjointEntry_measurable432 U hU x (actualBandComparisonRoute p) a b)

theorem actualBandCappedDifferenceEntry_measurable432
    (x:Paper.Lattice N)(η K:ℝ)(p:ActualOccupiedTwoBandPaths)(a b:Fin 3):
    Measurable (fun z=>actualBandCappedDifference (U z) x η K p a b):=by
  have hHS:Measurable (fun z=>actualBandColorHSsq (actualBandColorDifference (U z) x p)):=by
    unfold actualBandColorHSsq
    apply Finset.measurable_sum
    intro c _
    apply Finset.measurable_sum
    intro d _
    exact (actualBandColorDifferenceEntry_measurable432 U hU x p c d).norm.pow 2
  have hχ:Measurable actualBareBlockProfile:=by
    unfold actualBareBlockProfile
    exact Real.continuous_smoothTransition.measurable.comp
      ((measurable_const.sub measurable_id).div_const 3)
  simp only [actualBandCappedDifference,Matrix.smul_apply,smul_eq_mul]
  exact (Complex.measurable_ofReal.comp
    (hχ.comp (hHS.div_const _))).mul
    (actualBandColorDifferenceEntry_measurable432 U hU x p a b)

theorem actualFirstVariableSmoothEntry_measurable432
    (L m:ℕ)(cut:Paper.Lattice N)(readMap:(Paper.Lattice N×Fin 4)→List Read)
    (stride:ℕ)(a:ℝ)(x:SpinSite N)(y:SpinSite M)
    (p:ActualFirstVariablePathChoice L m)(c d:Fin 3):
    Measurable (fun z=>(actualFirstVariableSmoothColorColumnBank L m (U z) cut
      readMap stride a).coeff x y p c d):=by
  unfold actualFirstVariableSmoothColorColumnBank
  dsimp
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul
      (actualOccupiedTransportAdjointEntry_measurable432 U hU x.1
        (actualFirstVariableRoute L m p) c d)
  · exact measurable_const

theorem actualFirstVariableBandEntry_measurable432
    (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath)(c d:Fin 3):
    Measurable (fun z=>actualFirstVariableBandBlockCoeff W hW m (U z) cut x y p c d):=by
  unfold actualFirstVariableBandBlockCoeff
  dsimp
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul
      (actualOccupiedTransportAdjointEntry_measurable432 U hU x.1
        (actualOccupiedOrderedRoute p.1 p.2) c d)
  · exact measurable_const

theorem actualFirstVariableBandErrorEntry_measurable432
    (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3):
    Measurable (fun z=>actualFirstVariableBandBlockErrorCoeff W hW m (U z) cut η K x y p c d):=by
  unfold actualFirstVariableBandBlockErrorCoeff
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul
      (actualBandCappedDifferenceEntry_measurable432 U hU x.1 η K p.1 c d)
  · exact measurable_const

theorem actualFirstVariableCorrectorEntry_measurable432
    (L m:ℕ)(hL:0<L)(ζ:ℂ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (i j:SpinCompression N M)(p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualFirstVariableCompressionCorrectorBank L m hL ζ (U z) cut
      readMap a).coeff i j p c d):=by
  unfold actualFirstVariableCompressionCorrectorBank
  dsimp
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul
      (actualOccupiedTransportAdjointEntry_measurable432 U hU
        (actualSpinCompressionFineSite L i)
        (canonicalRoute (actualSpinCompressionLift L hL i j p)) c d)
  · exact measurable_const

theorem actualFirstVariableFreeParticleEntry_measurable432
    (L m:ℕ)(hL:0<L)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (i:SpinSite M)(j:SpinSite N)(p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualFirstVariableFreeParticleEndBank L m hL (U z) cut
      readMap a).coeff i j p c d):=by
  unfold actualFirstVariableFreeParticleEndBank
  dsimp
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul
      (actualOccupiedTransportAdjointEntry_measurable432 U hU
        (actualSmoothRoot L i.1) (canonicalRoute (actualFreeEndLift L hL j p true)) c d)
  · exact measurable_const

theorem actualFirstVariableFreeHoleEntry_measurable432
    (L m:ℕ)(hL:0<L)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (i:SpinSite N)(j:SpinSite M)(p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualFirstVariableFreeHoleEndBank L m hL (U z) cut
      readMap a).coeff i j p c d):=by
  unfold actualFirstVariableFreeHoleEndBank
  dsimp
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul
      (actualOccupiedTransportAdjointEntry_measurable432 U hU
        i.1 (canonicalRoute (actualFreeEndLift L hL i p false)) c d)
  · exact measurable_const

end
end Step17Source.Occupied.Marked
