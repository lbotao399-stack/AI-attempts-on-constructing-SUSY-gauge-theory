import GoT.Proof.VectorMeasure
import GoT.Proof.BorelCalculus
import GoT.Proof.CalculusLaws
import GoT.Proof.JointSpectrum
import GoT.Proof.FieldTranslation
import GoT.Proof.BandFrame
import GoT.Proof.PointBlocks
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
import WardProof.GroupFacts
import WardProof.SpectrumModel
import WardProof.LorentzCover
import WardProof.LorentzModel
import WardProof.SectorModel
import WardProof.SpinTwoTable
import GoT.Proof.ExpansionMotion
import WardProof.ShortOperator
import WardProof.PairDictionary
import WardProof.RadialExists
import WardProof.AngularDerivative
import WardProof.MeanWardLimit
import WardProof.AngularDescent
import WardProof.AngularFrame
import WardProof.SheetExists
import WardLib.Glue
import SectorGap.RegisteredModel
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
import WardProof.StressOrdinary
import SectorGap.CompactChart
import D4Bridge.CurrentProfile
import D4Bridge.CurrentReality
import D4Bridge.SlotMeasurements
import XuGap.ContinuumGap

/-!
# Continuum data obtained before any gap theorem

The wiring of the field and product proofs is adapted from the pinned
GapOfTheory file. It stops at the construction of the model, spin data,
short-distance word, physical circles and charge. No spectral gap or gap implication is
used here.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Ward XuGap XuGap.NativeSchwartz

namespace SectorGap
open CompactChart

structure Continuum (T : Theory) where
  M : Model T
  Fr : Frame M
  Hk : Hook M
  B : TensorBasis (Lab T)
  law : TensorLaw Fr.P B
  axis : Hk.W.act = B.axis diagonalRate
  Y : SpecialTensor Fr.R
  W : Words Fr Hk
  registered : Register.HasRegistry M
  currentUnit : M.c = 1
  charge : weakNormalization M.C 2
  conjugate : ∀ (sy : SYM T) p v, M.Z.fields.conjugate (p,v) = (p,WardProof.FieldsModel.st sy v)
  circles : PhysicalCircles M.C (M.C.mean M.s)

variable {T : Theory} (h : SYM T)

set_option maxHeartbeats 1800000 in
theorem continuum (h : SYM T) : Nonempty (Continuum T) := by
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
  have hGroupFacts : GoT.Ward.GroupFacts := GoT.WardProof.GroupFacts
  have hSpectrumModel : GoT.Ward.SpectrumModel := GoT.WardProof.SpectrumModel oJointSpectrum oEnergyDense
  have hLorentzCover : GoT.Ward.LorentzCover := GoT.WardProof.LorentzCover
  have hLorentzModel : GoT.Ward.LorentzModel := GoT.WardProof.LorentzModel oCalculusLaws oEnergyDense hGroupFacts hLorentzCover
  have hSectorModel : GoT.Ward.SectorModel := GoT.WardProof.SectorModel oFieldTranslation oRotationCovariance
  have hSpinTwoTable : GoT.Ward.SpinTwoTable := GoT.WardProof.SpinTwoTable oOppositeCurl oAdjointAlgebra
  have hMultipletModel : UnitCurrent.UnitMultiplet := UnitCurrent.build oLabelAlgebra oAxialReal oStaticField oVacuumValue oOppositeCurl hSpinTwoTable
  have hModelExists := UnitCurrent.choose hLorentzModel oPointField oPointBlocks oAdjointAlgebra hSectorModel hMultipletModel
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
  have oExpansionMotion : GoT.Stmt.ExpansionMotion := GoT.Proof.ExpansionMotion oSeparation oFieldTranslation oEnergyDense oPointField
  have hShortOperator : GoT.Ward.ShortOperator := GoT.WardProof.ShortOperator oPointBlocks
  have hPairDictionary : GoT.Ward.PairDictionary := GoT.WardProof.PairDictionary oPointBlocks oEnergyDense
  have hRadialExists : GoT.Ward.RadialExists := GoT.WardProof.RadialExists hShortOperator hDictionary hPairDictionary
  have hAngularDerivative : GoT.Ward.AngularDerivative := GoT.WardProof.AngularDerivative oExpansionMotion oPointField oVacuumValue oStaticField oRotationCovariance hAngularFinite
  have hMeanWardLimit : GoT.Ward.MeanWardLimit := GoT.WardProof.MeanWardLimit hRadialRules hStarDescent
  have hAngularDescent : GoT.Ward.AngularDescent := GoT.WardProof.AngularDescent hRadialRules hAngularDerivative hStarDescent
  have hAngularFrame : GoT.Ward.AngularFrame := GoT.WardProof.AngularFrame oRotationCovariance hAngularFinite hStarDescent hUnitaryDense
  have hSheetExists : GoT.Ward.SheetExists := GoT.WardProof.SheetExists oRotationCovariance hAngularFinite hAngularDerivative hStarDescent hMeanWardLimit hAngularDescent hAngularFrame hShortOperator hDictionary hProductExists hPairDictionary
  have hStressOrdinary : GoT.Ward.StressOrdinary := GoT.WardProof.StressOrdinary
  have hChargeExists := UnitCurrent.charge oLabelAlgebra hStressOrdinary hDictionary
  obtain ⟨b⟩ := hSpectrumModel T h
  obtain ⟨raw,_,_,pin,star⟩ := hModelExists T h b
  obtain ⟨⟨pre,_⟩,_,_⟩ := hFrameExists T h raw
  obtain ⟨M,unit,reg,conjugate⟩ := Register.attach raw pre h hMultipletModel pin star
  obtain ⟨⟨Fr,_⟩,_,_⟩ := hFrameExists T h M
  obtain ⟨Hk, B, law, ax⟩ := hHookExists T h M Fr
  obtain ⟨Y⟩ := hTensorExists T h M Fr
  obtain ⟨W⟩ := hProductExists T h M Fr Hk
  have charge := hChargeExists T h M unit
  obtain ⟨rad,grad⟩ := hRadialExists T h M Fr Y
  obtain ⟨d₁,d₂,Δ,K,sheet⟩ := hSheetExists T h M Fr law.weights Hk W
  have sp : XuGap.SpacelikeInputs W.X law.weights Δ K := fun x₀ e =>
    ⟨grad x₀ e, fun u hu h' => sheet x₀ e u hu h'⟩
  obtain ⟨g₁,g₂,g₃⟩ := hGroupFacts
  have circles := GlueLemma.circles_of_spacelike (law.content ax) (law.current ax)
    law.weights W.X rad sp
  exact ⟨⟨M,Fr,Hk,B,law,ax,Y,W,reg,unit,charge,fun _ => conjugate,circles⟩⟩

namespace Continuum

variable (A : Continuum T)

theorem parity_of_test : testParity (chart A.M h) :=
  labels_parity (parity A.M h A.Fr).label

theorem restrict_parity {p : Bool} {v : Lab T} (a : A.M.C.HasParity p v) :
    (chart A.M h).HasParity p v :=
  MultipletChart.parity_iff.mpr
    ⟨fun i => a.1 i.val, Or.inl ((parity A.M h A.Fr).label p v)⟩

def special : SpecialTensor (lorentz A.M h A.Fr) where
  table := A.Y.table
  anchor := A.Y.anchor
  even v := A.restrict_parity h (A.Y.even v)
  rotate := A.Y.rotate

theorem tensor : TensorLaw (parity A.M h A.Fr) A.B :=
  ⟨A.law.grade, A.law.turn⟩

theorem ward : TensorWard (fields A.M h) A.B := by
  intro y hy
  rw [← A.axis]
  exact A.Hk.W.ward y hy

theorem source : ScalarSource (chart A.M h) A.M.s A.M.one where
  scalar := A.restrict_parity h A.W.X.src.scalar
  identity := A.restrict_parity h A.W.X.src.identity
  smears i := A.W.X.src.smears i.val
  constant i := A.W.X.src.constant i.val
  unit := A.W.X.src.unit
  invariant := A.W.X.src.invariant

/-- Compact tests use exactly the old names in the measured stress. -/
theorem stress : StressNormalization (chart A.M h) (fzStress (fields A.M h) 2) :=
  normalization_of_charge 2 (translation_of_words (A.parity_of_test h) 2 A.charge)

end Continuum
end SectorGap

#print axioms SectorGap.continuum
#print axioms SectorGap.Continuum.ward
#print axioms SectorGap.Continuum.tensor
#print axioms SectorGap.Continuum.source
#print axioms SectorGap.Continuum.stress
