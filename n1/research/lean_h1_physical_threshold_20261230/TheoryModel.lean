import GapOfTheory

/-!
# Reuse the model construction for the same physical theory

The following is the model-building subgraph of GoT.gapOfTheory,
factored out of that proof so that its joint spectrum is accessible.
No choice or uniqueness of the chart is needed.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem model_exists (h : SYM T) : Nonempty (Model T) := by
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
  have hGroupFacts : GoT.Ward.GroupFacts := GoT.WardProof.GroupFacts
  have hSpectrumModel : GoT.Ward.SpectrumModel := GoT.WardProof.SpectrumModel oJointSpectrum oEnergyDense
  have hLorentzCover : GoT.Ward.LorentzCover := GoT.WardProof.LorentzCover
  have hLorentzModel : GoT.Ward.LorentzModel := GoT.WardProof.LorentzModel oCalculusLaws oEnergyDense hGroupFacts hLorentzCover
  have hFieldsModel : GoT.Ward.FieldsModel := GoT.WardProof.FieldsModel oPointField oPointBlocks oFieldTranslation oAdjointAlgebra oVacuumValue
  have hSectorModel : GoT.Ward.SectorModel := GoT.WardProof.SectorModel oFieldTranslation oRotationCovariance
  have hSpinTwoTable : GoT.Ward.SpinTwoTable := GoT.WardProof.SpinTwoTable oOppositeCurl oAdjointAlgebra
  have hMultipletModel : GoT.Ward.MultipletModel := GoT.WardProof.MultipletModel oLabelAlgebra oAxialReal oStaticField oVacuumValue oOppositeCurl hSpinTwoTable
  have hModelExists : GoT.Ward.ModelExists := GoT.WardProof.ModelExists hLorentzModel hFieldsModel hSectorModel hMultipletModel
  obtain ⟨b⟩ := hSpectrumModel T h
  obtain ⟨M, _⟩ := hModelExists T h b
  exact ⟨M⟩

#print axioms GoT.Physical.model_exists
end GoT.Physical
