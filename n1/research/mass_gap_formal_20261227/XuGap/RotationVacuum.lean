import XuGap.RotationLocal
import XuGap.VacuumContinuity

/-!
# The orbit of the physical odd vacuum column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : ShortSeed 1) (hi : X.fields.parity i = true)
variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

omit [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [CompleteSpace H] in
theorem JointSpectrum.spatial_one (S : JointSpectrum H) (v : H) :
    (S.spatialAt 1).μ v = S.μ v := by
  change (S.μ v).map (fun p : FourMomentum => (1:ℝ) • p) = _
  simp only [one_smul]
  exact Measure.map_id

include hc hi in
theorem ContinuumSector.odd_orbit :
    Nonempty (VacuumOrbit (S.spatialAt 1) 24
      (X.oddColumn unitScale i u.f X.fields.vacuum)
      (X.oddColumn unitScale (X.fields.conjugate i) u.f X.fields.vacuum)) := by
  obtain ⟨r,hu,ht,hr⟩ := X.action.rotation_chart hc
  refine ⟨{
    V := fun x y => (X.action.motion (r (x,y))).W
    unit := fun z => ?_
    strong := fun z => (X.action.continuous z).continuousAt.comp ht
    cov := ?_
    far := fun x y _ x' y' _ => ContinuumSector.turned_pair u hi (hr (x,y)) (hr (x',y'))
  }⟩
  · change (X.action.motion (r 0)).W z = z
    rw [hu,X.action.one]
  intro x y _ s hs
  rw [S.spatial_one,S.spatial_one,measureReal_def,measureReal_def,
    (X.action.motion (r (x,y))).push hs,hr]
  rfl

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet X.fields.susy V τ} {a : MultipletLabels X F} (b : AxialSpin a)

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
include b in
theorem AxialSpin.momentum_cont (p : FourMomentum) :
    Continuous fun g => X.action.momentum g p := by
  have h := splitPosition_continuous.comp (b.motion_cont (jointVector p))
  change Continuous (fun g => splitPosition (jointVector
    (X.action.momentum g (splitPosition (jointVector p))))) at h
  simpa only [split_jointVector] using h

#print axioms XuGap.JointSpectrum.spatial_one
#print axioms XuGap.ContinuumSector.odd_orbit
#print axioms XuGap.AxialSpin.momentum_cont

end XuGap
