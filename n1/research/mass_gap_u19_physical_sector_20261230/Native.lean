import PhysicalSector.Charge
import PhysicalSector.Measurements

/-! Extract the angular and radial part of GoT.gapOfTheory before its
spectral conclusion. Here M is arbitrary and remains fixed. -/
noncomputable section
open MeasureTheory Filter Topology GoT GoT.Ward XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate
namespace PhysicalSector

variable {T : Theory} {M : Model T} {ξ w : ℂ}

theorem circles_input :
    FrameExists ∧ HookExists ∧ TensorExists ∧ ProductExists ∧ RadialExists ∧ SheetExists := by
  have oSymbolBound : GoT.Stmt.SymbolBound := GoT.Proof.SymbolBound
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
  have oVacuumMean : GoT.Stmt.VacuumMean := GoT.Proof.VacuumMean
  have oChiralPair : GoT.Stmt.ChiralPair := GoT.Proof.ChiralPair oLabelAlgebra oFieldTranslation oVacuumMean
  have oCondensateSquare : GoT.Stmt.CondensateSquare := GoT.Proof.CondensateSquare oChiralPair oVacuumValue
  have oSeparation : GoT.Stmt.Separation := GoT.Proof.Separation oPointField
  have oExpansionCompatible : GoT.Stmt.ExpansionCompatible := GoT.Proof.ExpansionCompatible oSeparation oFieldTranslation oEnergyDense
  have oDescentForm : GoT.Stmt.DescentForm := GoT.Proof.DescentForm oLabelAlgebra oRotationCovariance
  have oExpansionMotion : GoT.Stmt.ExpansionMotion := GoT.Proof.ExpansionMotion oSeparation oFieldTranslation oEnergyDense oPointField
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
  have hRadialExists : GoT.Ward.RadialExists := GoT.WardProof.RadialExists hShortOperator hDictionary hPairDictionary
  have hAngularDerivative : GoT.Ward.AngularDerivative := GoT.WardProof.AngularDerivative oExpansionMotion oPointField oVacuumValue oStaticField oRotationCovariance hAngularFinite
  have hMeanWardLimit : GoT.Ward.MeanWardLimit := GoT.WardProof.MeanWardLimit hRadialRules hStarDescent
  have hAngularDescent : GoT.Ward.AngularDescent := GoT.WardProof.AngularDescent hRadialRules hAngularDerivative hStarDescent
  have hAngularFrame : GoT.Ward.AngularFrame := GoT.WardProof.AngularFrame oRotationCovariance hAngularFinite hStarDescent hUnitaryDense
  have hSheetExists : GoT.Ward.SheetExists := GoT.WardProof.SheetExists oRotationCovariance hAngularFinite hAngularDerivative hStarDescent hMeanWardLimit hAngularDescent hAngularFrame hShortOperator hDictionary hProductExists hPairDictionary
  exact ⟨hFrameExists, hHookExists, hTensorExists, hProductExists, hRadialExists, hSheetExists⟩

set_option maxHeartbeats 800000 in
theorem native (h : SYM T) (a : Matched M ξ w) :
    XuGap.PhysicalCircles M.C (M.C.mean M.s) ∧
    Measurements M.Z (stressLabel M.C (2 * M.c)) := by
  obtain ⟨g₁, g₂, g₃⟩ := WardProof.GroupFacts
  obtain ⟨t5, t6, t7, t8, t9, t10⟩ := circles_input
  obtain ⟨⟨Fr, _⟩, real, cover⟩ := t5 T h M
  obtain ⟨Hk, B₀, law, act⟩ := t6 T h M Fr
  obtain ⟨Y⟩ := t7 T h M Fr
  obtain ⟨u⟩ := t8 T h M Fr Hk
  obtain ⟨rad, grad⟩ := t9 T h M Fr Y
  obtain ⟨d₁, d₂, Δ, K, sheet⟩ := t10 T h M Fr law.weights Hk u
  have sp : XuGap.SpacelikeInputs u.X law.weights Δ K := fun x₀ h₀ =>
    ⟨grad x₀ h₀, fun v hv e => sheet x₀ h₀ v hv e⟩
  have circ := GlueLemma.circles_of_spacelike (law.content act) (law.current act) law.weights
    u.X rad sp
  obtain ⟨cap⟩ := Fr.B.has_cap
  have par := labels_parity Fr.P.label
  have nz := mul_ne_zero two_ne_zero M.c_ne
  exact ⟨circ, measurements M.C Fr.B Fr.R.current a.nonzero cap real circ
    (current_stress_pair M.F nz) (stressLabel M.C (2 * M.c)) (stress_matching M.C (2 * M.c))
    (current_real real (2 * M.c)) (ward_of_tests (tests_of_points cover) par)
    (physicalStress M.C par (2 * M.c) (weak_ordinary M.C par (2 * M.c) (charge h a)))⟩

#print axioms PhysicalSector.circles_input
#print axioms PhysicalSector.native
end PhysicalSector
