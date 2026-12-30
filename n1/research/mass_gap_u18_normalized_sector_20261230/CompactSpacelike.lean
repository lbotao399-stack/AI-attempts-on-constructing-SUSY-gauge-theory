import PhysicalSector.CompactProduct

/-! Transport the angular Ward operation and all spacelike traces.
No change in the angular column, probes, modes, or remainder. -/
noncomputable section
open GoT GoT.Ward XuGap
namespace PhysicalSector

variable {T : Theory} {M : Model T} (h : SYM T) {s l : Lab T}
  {B : SpinKinematics M.Z.action} {R : PointLorentz M.C B} {P : PointParity R}
  {W : PointRotation (M.F.rightHook.q (spinUnit 1))}
  {I : Type} {P₀ : Separated I (Lab T)} {Φ : AngularWord P₀ Unit} {L : FinitePart}
  {X : ChiralProduct P W s l Φ L} {a : R.Weights}
  {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {K : AngularColumn P₀ E₂}
  {ω : UnitSphere₃} {u : WeylPair} {r : RestAxes B u}

def compact_mean_ward (h : SYM T) (m : MeanWard M.F u Φ) :
    MeanWard (compact_fields M h) u Φ := ⟨m.U, m.Q, m.T, m.charge, m.momentum, m.separated⟩

set_option maxHeartbeats 700000 in
def compact_sheet (h : SYM T) (b : AngularSheet X a Δ ω K r) :
    AngularSheet (compact_product h X) a Δ ω K r where
  mean := compact_mean_ward h b.mean
  coeff := b.coeff
  angular := b.angular
  stabilizer := b.stabilizer
  trace := ⟨b.trace.order, b.trace.err, b.trace.decay, b.trace.reads⟩

theorem compact_spacelike (sp : SpacelikeInputs X a Δ K) :
    SpacelikeInputs (compact_product h X) a Δ K := by
  intro x hx
  obtain ⟨grad, sheet⟩ := sp x hx
  refine ⟨compact_gradient h grad, fun v hv e => ?_⟩
  obtain ⟨q⟩ := sheet v hv e
  exact ⟨compact_sheet h q⟩

#print axioms PhysicalSector.compact_mean_ward
#print axioms PhysicalSector.compact_sheet
#print axioms PhysicalSector.compact_spacelike
end PhysicalSector
