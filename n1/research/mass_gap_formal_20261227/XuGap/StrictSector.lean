import XuGap.ConeStrict
import XuGap.SectorLift
import XuGap.SectorCharges

/-!
# The strict tensor estimate on the common vacuum sector

Use the same vacuum, generators, domain, energy projection and field
readings in the timelike bound, the null-cone calculation and the
measurement estimates. A match is an identity of field coordinates.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) {F : PointMultiplet Z.fields.susy V τ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum} [SigmaFinite μ] {L : Momentum → V →ₗ[ℂ] Y}
    {R : Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a : SpectralOrbit R μ (axialWeight (fun k => F.axialForm (L k)))}
    {P : ℝ → H →L[ℂ] H}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {T : ShellTranslations P (Z.fields.vacuum : H)}
    {U : SpinStress V} {κ : ℝ} {l : ℂ}
    {A A' : CompressedSpinor H} {v : ℂ} {S : ℝ}
    {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : V →ₛₗ[starRingEnd ℂ] V}
    (m : TensorMotion O W F Z.energy Z.fields.vacuum T X A A' S v)
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ S)
    (b : SpinCover a) (η : Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (c : VacuumResolution F m.joint Z.fields.vacuum X μ L)
    (d : ∀ E, 0 < E → E ≤ 1/8 → Nonempty (BandActions F Z.energy X E))
    (u : ∀ i j k, OuterBands T (X (cartesian (F.tensor U κ l) i j k)))

    (i : TripleIndex → ι)
    (matchTensor : ∀ p, X (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2) =
      originOp (Z.fields.form (i p)))

include h ht hk ha hl hs b η c d u matchTensor in
theorem ContinuumSector.strict_components :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      (∀ E : ℝ, 0 < E → E ≤ 1/8 →
        ‖originOp (Z.fields.form (i p)) E‖ ≤ C * E^5) ∧
      StrictVacuum (originOp (Z.fields.form (i p))) Z.fields.vacuum := by
  obtain ⟨C,hc,hb,hv⟩ := m.strict_vacuum h ht hk ha hl hs b η c d u
  refine ⟨C,hc,fun p => ?_⟩
  rw [← matchTensor p]
  exact ⟨hb p.1 p.2.1 p.2.2,hv p.1 p.2.1 p.2.2⟩

include h ht hk ha hl hs b η c d u matchTensor in
theorem ContinuumSector.strict_tensor (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ E in 𝓝[>] (0:ℝ),
      magnitude (fun p => originOp (Z.fields.form (i p))) E ≤ δ * E^5 := by
  obtain ⟨C,_,hb⟩ := Z.strict_components m h ht hk ha hl hs b η c d u i matchTensor
  exact Z.sector_lift loc ward i hi
    (fun p => ⟨1/8,C,by norm_num,(hb p).1⟩) (fun p => (hb p).2)

#print axioms XuGap.ContinuumSector.strict_components
#print axioms XuGap.ContinuumSector.strict_tensor

end XuGap
