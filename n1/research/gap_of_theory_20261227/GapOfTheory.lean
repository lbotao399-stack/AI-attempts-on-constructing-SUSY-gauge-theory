import GoT.Stmt.Root
import GoT.Proof.SymbolBound
import GoT.Proof.VectorMeasure
import GoT.Proof.BorelCalculus
import GoT.Proof.CalculusLaws
import GoT.Proof.JointSpectrum
import GoT.Proof.EnergyDense
import GoT.Proof.LowEnergy
import GoT.Proof.TransferSupport
import GoT.Proof.PointField
import GoT.Proof.FieldTranslation
import GoT.Proof.BandFrame
import GoT.Proof.PointBlocks
import GoT.Proof.RealFormDense
import GoT.Proof.AdjointAlgebra
import GoT.Proof.VacuumValue
import GoT.Proof.LabelAlgebra
import GoT.Proof.RotationCovariance
import GoT.Proof.StaticField
import GoT.Proof.AxialReal
import GoT.Proof.OppositeCurl
import GoT.Proof.VacuumMean
import GoT.Proof.ChiralPair
import GoT.Proof.CondensateSquare
import GoT.Proof.Separation
import GoT.Proof.ExpansionCompatible
import GoT.Proof.DescentForm
import GoT.Proof.ExpansionMotion
import WardProof.GroupFacts
import WardProof.SpectrumModel
import WardProof.LorentzCover
import WardProof.LorentzModel
import WardProof.FieldsModel
import WardProof.SectorModel
import WardProof.SpinTwoTable
import WardProof.MultipletModel
import WardProof.ModelExists
import WardProof.FrameExists
import WardProof.RotationAct
import WardProof.Dictionary
import WardProof.UnitaryDense
import WardProof.HookExists
import WardProof.TensorExists
import WardProof.StarRing
import WardProof.AngularFinite
import WardProof.ScalarPart
import WardProof.MeanCoefficient
import WardProof.RadialRules
import WardProof.MeanRing
import WardProof.StarDescent
import WardProof.LabelProjection
import WardProof.ProductExists
import WardProof.ShortOperator
import WardProof.PairDictionary
import WardProof.RadialExists
import WardProof.AngularDerivative
import WardProof.MeanWardLimit
import WardProof.AngularDescent
import WardProof.AngularFrame
import WardProof.SheetExists
import WardProof.StressOrdinary
import WardProof.ChargeExists
import WardProof.GapBack
import WardProof.Goal

/-! The mass gap theorem. `GoT.Stmt.Root` is `GapOfTheory` of `GoT/Defs.lean`. Put together from the proof files.
`GoT/Proof` holds statements about `SYM` alone; `WardProof` carries them to upstream's types and to `WardLib/Glue.lean`. -/

/-- The mass gap from the clauses that the proof uses: the short-distance expansion only for fields of dimension at most 5. -/
theorem GoT.gapOfCore : ∀ T : GoT.Theory, GoT.Core T → GoT.MassGap T :=
  have oSymbolBound : GoT.Stmt.SymbolBound := GoT.Proof.SymbolBound
  have oVectorMeasure : GoT.Stmt.VectorMeasure := GoT.Proof.VectorMeasure oSymbolBound
  have oBorelCalculus : GoT.Stmt.BorelCalculus := GoT.Proof.BorelCalculus oVectorMeasure
  have oCalculusLaws : GoT.Stmt.CalculusLaws := GoT.Proof.CalculusLaws
  have oJointSpectrum : GoT.Stmt.JointSpectrum := GoT.Proof.JointSpectrum oBorelCalculus oCalculusLaws
  have oEnergyDense : GoT.Stmt.EnergyDense := GoT.Proof.EnergyDense oSymbolBound
  have oLowEnergy : GoT.Stmt.LowEnergy := GoT.Proof.LowEnergy oSymbolBound
  have oTransferSupport : GoT.Stmt.TransferSupport := GoT.Proof.TransferSupport oLowEnergy
  have oPointField : GoT.Stmt.PointField := GoT.Proof.PointField oLowEnergy oEnergyDense oTransferSupport
  have oFieldTranslation : GoT.Stmt.FieldTranslation := GoT.Proof.FieldTranslation
  have oBandFrame : GoT.Stmt.BandFrame := GoT.Proof.BandFrame oLowEnergy oEnergyDense
  have oPointBlocks : GoT.Stmt.PointBlocks := GoT.Proof.PointBlocks oPointField oLowEnergy oEnergyDense oFieldTranslation oBandFrame
  have oRealFormDense : GoT.Stmt.RealFormDense := GoT.Proof.RealFormDense
  have oAdjointAlgebra : GoT.Stmt.AdjointAlgebra := GoT.Proof.AdjointAlgebra oRealFormDense
  have oVacuumValue : GoT.Stmt.VacuumValue := GoT.Proof.VacuumValue oRealFormDense
  have oLabelAlgebra : GoT.Stmt.LabelAlgebra := GoT.Proof.LabelAlgebra oFieldTranslation
  have oRotationCovariance : GoT.Stmt.RotationCovariance := GoT.Proof.RotationCovariance oLabelAlgebra oRealFormDense
  have oStaticField : GoT.Stmt.StaticField := GoT.Proof.StaticField oLabelAlgebra oFieldTranslation
  have oAxialReal : GoT.Stmt.AxialReal := GoT.Proof.AxialReal oLabelAlgebra oAdjointAlgebra oStaticField oVacuumValue
  have oOppositeCurl : GoT.Stmt.OppositeCurl := GoT.Proof.OppositeCurl oLabelAlgebra oAdjointAlgebra oStaticField
  have oVacuumMean : GoT.Stmt.VacuumMean := GoT.Proof.VacuumMean
  have oChiralPair : GoT.Stmt.ChiralPair := GoT.Proof.ChiralPair oLabelAlgebra oFieldTranslation oVacuumMean
  have oCondensateSquare : GoT.Stmt.CondensateSquare := GoT.Proof.CondensateSquare oChiralPair oVacuumValue
  have oSeparation : GoT.Stmt.Separation := GoT.Proof.Separation oPointField
  have oExpansionCompatible : GoT.Stmt.ExpansionCompatible := GoT.Proof.ExpansionCompatible oSeparation oFieldTranslation oEnergyDense
  have oDescentForm : GoT.Stmt.DescentForm := GoT.Proof.DescentForm oLabelAlgebra oRotationCovariance
  have oExpansionMotion : GoT.Stmt.ExpansionMotion := GoT.Proof.ExpansionMotion oSeparation oFieldTranslation oEnergyDense oPointField
  have hGroupFacts : GoT.Ward.GroupFacts := GoT.WardProof.GroupFacts
  have hSpectrumModel : GoT.Ward.SpectrumModel := GoT.WardProof.SpectrumModel oJointSpectrum oEnergyDense
  have hLorentzCover : GoT.Ward.LorentzCover := GoT.WardProof.LorentzCover
  have hLorentzModel : GoT.Ward.LorentzModel := GoT.WardProof.LorentzModel oCalculusLaws oEnergyDense hGroupFacts hLorentzCover
  have hFieldsModel : GoT.Ward.FieldsModel := GoT.WardProof.FieldsModel oPointField oPointBlocks oFieldTranslation oAdjointAlgebra oVacuumValue
  have hSectorModel : GoT.Ward.SectorModel := GoT.WardProof.SectorModel oFieldTranslation oRotationCovariance
  have hSpinTwoTable : GoT.Ward.SpinTwoTable := GoT.WardProof.SpinTwoTable oOppositeCurl oAdjointAlgebra
  have hMultipletModel : GoT.Ward.MultipletModel := GoT.WardProof.MultipletModel oLabelAlgebra oAxialReal oStaticField oVacuumValue oOppositeCurl hSpinTwoTable
  have hModelExists : GoT.Ward.ModelExists := GoT.WardProof.ModelExists hLorentzModel hFieldsModel hSectorModel hMultipletModel
  have hFrameExists : GoT.Ward.FrameExists := GoT.WardProof.FrameExists oRotationCovariance oVacuumValue
  have hRotationAct : GoT.Ward.RotationAct := GoT.WardProof.RotationAct oAdjointAlgebra oRotationCovariance oStaticField oVacuumValue oLabelAlgebra
  have hDictionary : GoT.Ward.Dictionary := GoT.WardProof.Dictionary oLabelAlgebra
  have hUnitaryDense : GoT.Ward.UnitaryDense := GoT.WardProof.UnitaryDense
  have hHookExists : GoT.Ward.HookExists := GoT.WardProof.HookExists oRotationCovariance oStaticField oVacuumValue hRotationAct hDictionary hUnitaryDense
  have hTensorExists : GoT.Ward.TensorExists := GoT.WardProof.TensorExists oRotationCovariance
  have hStarRing : GoT.Ward.StarRing := GoT.WardProof.StarRing oAdjointAlgebra oCondensateSquare oVacuumValue
  have hAngularFinite : GoT.Ward.AngularFinite := GoT.WardProof.AngularFinite
  have hScalarPart : GoT.Ward.ScalarPart := GoT.WardProof.ScalarPart hUnitaryDense
  have hMeanCoefficient : GoT.Ward.MeanCoefficient := GoT.WardProof.MeanCoefficient hAngularFinite hScalarPart hUnitaryDense
  have hRadialRules : GoT.Ward.RadialRules := GoT.WardProof.RadialRules oExpansionCompatible oVacuumValue oStaticField oRotationCovariance
  have hMeanRing : GoT.Ward.MeanRing := GoT.WardProof.MeanRing hStarRing hRadialRules hMeanCoefficient hScalarPart
  have hStarDescent : GoT.Ward.StarDescent := GoT.WardProof.StarDescent oDescentForm oAdjointAlgebra oAxialReal oLabelAlgebra oRotationCovariance
  have hLabelProjection : GoT.Ward.LabelProjection := GoT.WardProof.LabelProjection oRotationCovariance hUnitaryDense
  have hProductExists : GoT.Ward.ProductExists := GoT.WardProof.ProductExists oStaticField oVacuumValue hStarRing hMeanCoefficient hMeanRing hStarDescent hDictionary hLabelProjection
  have hShortOperator : GoT.Ward.ShortOperator := GoT.WardProof.ShortOperator oPointBlocks
  have hPairDictionary : GoT.Ward.PairDictionary := GoT.WardProof.PairDictionary oPointBlocks oEnergyDense
  have hRadialExists : GoT.Ward.RadialExists := GoT.WardProof.RadialExists oLabelAlgebra hShortOperator hDictionary hPairDictionary
  have hAngularDerivative : GoT.Ward.AngularDerivative := GoT.WardProof.AngularDerivative oExpansionMotion oPointField oVacuumValue oStaticField oRotationCovariance hAngularFinite
  have hMeanWardLimit : GoT.Ward.MeanWardLimit := GoT.WardProof.MeanWardLimit hRadialRules hStarDescent
  have hAngularDescent : GoT.Ward.AngularDescent := GoT.WardProof.AngularDescent hRadialRules hAngularDerivative hStarDescent
  have hAngularFrame : GoT.Ward.AngularFrame := GoT.WardProof.AngularFrame oRotationCovariance hAngularFinite hStarDescent hUnitaryDense
  have hSheetExists : GoT.Ward.SheetExists := GoT.WardProof.SheetExists oRotationCovariance hAngularFinite hAngularDerivative hStarDescent hMeanWardLimit hAngularDescent hAngularFrame hShortOperator hDictionary hProductExists hPairDictionary
  have hStressOrdinary : GoT.Ward.StressOrdinary := GoT.WardProof.StressOrdinary
  have hChargeExists : GoT.Ward.ChargeExists := GoT.WardProof.ChargeExists oLabelAlgebra hStressOrdinary hDictionary
  have hGapBack : GoT.Ward.GapBack := GoT.WardProof.GapBack oEnergyDense
  have hGoal : GoT.Ward.Goal := GoT.WardProof.Goal hGroupFacts hSpectrumModel hModelExists hFrameExists hHookExists hTensorExists hProductExists hRadialExists hSheetExists hChargeExists hGapBack
  hGoal

theorem GoT.gapOfTheory : GoT.Stmt.Root := fun T h => GoT.gapOfCore T h.core

#print axioms GoT.gapOfCore
#print axioms GoT.gapOfTheory
