import XuGap.VacuumOrbitLaw

/-!
# No light-cone term in the tensor created by the actual supercharges
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} {a : MultipletLabels X F}
    {E : ℝ}

variable [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
    (b : AxialSpin a)
variable [LocallyCompactSpace L] [SecondCountableTopology L]
    {U : SpinStress V} {κ : ℝ} {l : ℂ}

omit [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
  [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem ContinuumSector.ground_zero (X : ContinuumSector S L ι) :
    X.fields.susy.P 0 X.fields.vacuum = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm ((X.energy.low 0 le_rfl _ X.ground).trans (by simp)) (norm_nonneg _)

include b in
theorem AxialSpin.currents (he : 0 < E) (z : WeylPair) :
    coneRead (S.interiorCut E) X.fields.vacuum a.read E (F.rightHook.currentCurl z) = 0 ∧
    coneRead (S.interiorCut E) X.fields.vacuum a.read E (F.leftHook.currentCurl z) = 0 := by
  let Z := coneRead (S.interiorCut E) X.fields.vacuum a.read E
  have h := b.no_light z
  have d {v : V} := (a.actions he.le).preserves (v := v) X.interior he X.ground_zero
  have hr (i : Fin 2) := (d (a.cone_zero he.le h.1) i).2
  have hl (i : Fin 2) := (d (a.cone_zero he.le h.2) i).1
  rw [(F.current_eq z).1,(F.current_eq z).2]
  constructor
  · change Z (z 0 • F.bar 0 (F.rightHook.axialCurl z) +
      z 1 • F.bar 1 (F.rightHook.axialCurl z)) = 0
    unfold Z
    rw [map_add,map_smul,map_smul,hr,hr,smul_zero,smul_zero,add_zero]
  change Z (z 0 • F.Q 0 (F.leftHook.axialCurl z) +
      z 1 • F.Q 1 (F.leftHook.axialCurl z)) = 0
  unfold Z
  rw [map_add,map_smul,map_smul,hl,hl,smul_zero,smul_zero,add_zero]

include b in
theorem AxialSpin.tensor (he : 0 < E) (h : StressPair F U κ)
    (hl : l = Complex.I ∨ l = -Complex.I) (i j k : Fin 4) :
    S.interiorCut E (a.read (cartesian (F.tensor U κ l) i j k) E X.fields.vacuum) =
      a.read (cartesian (F.tensor U κ l) i j k) E X.fields.vacuum := by
  let Z := coneRead (S.interiorCut E) X.fields.vacuum a.read E
  have d {v : V} := (a.actions he.le).preserves (v := v) X.interior he X.ground_zero
  have g := h.detects hl Z
    (fun i z => (d (b.currents he z).1 i).1)
    (fun i z => (d (b.currents he z).2 i).2)
  exact (sub_eq_zero.mp (cartesian_zero Z _ g i j k)).symm

#print axioms XuGap.ContinuumSector.ground_zero
#print axioms XuGap.AxialSpin.currents
#print axioms XuGap.AxialSpin.tensor

end XuGap
