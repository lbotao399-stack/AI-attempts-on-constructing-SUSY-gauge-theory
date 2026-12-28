import XuGap.SmallCutoffs

/-!
# Strict smallness of the maximum for the real projected tensor

B is the full cutoff of the Hamiltonian. P is restricted to the
strict timelike cone and enters only the preliminary vacuum argument.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {G : Superalgebra D} {F : PointMultiplet G V τ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum} [SigmaFinite μ] {L : Momentum → V →ₗ[ℂ] Y}
    {R : Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a : SpectralOrbit R μ (axialWeight (fun k => F.axialForm (L k)))}
    [CompleteSpace H] {P B : ℝ → H →L[ℂ] H} {o : D} {r : EnergyCut (G.P 0) B}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {T : ShellTranslations P (o : H)}
    {U : SpinStress V} {κ : ℝ} {l : ℂ}
    {A A' : CompressedSpinor H} {v : ℂ} {S : ℝ}
    {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : V →ₛₗ[starRingEnd ℂ] V}
    (m : TensorMotion O W F r o T X A A' S v)
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ S)
    (b : SpinCover a) (η : Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (c : VacuumResolution F m.joint o X μ L)
    (d : ∀ E, 0 < E → E ≤ 1/8 → Nonempty (BandActions F r X E))
    (u : ∀ i j k, OuterBands T (X (cartesian (F.tensor U κ l) i j k)))
    {ρ : ℝ} {p : ∀ E : LiftEnergy, LiftCuts (B E.val) (o:H)}
    {Z : SpatialSpectrum H}
    (dagger : ∀ z E, 0 < E → star (X z E) = X (M z) E)
    (points : ∀ i j k, Nonempty (LocalPoint ρ p Z D
      (X (cartesian (F.tensor U κ l) i j k))))

def tensorComponents (F : PointMultiplet G V τ) (U : SpinStress V) (κ : ℝ) (l : ℂ)
    (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H) (i : Fin 4 × Fin 4 × Fin 4) :=
  X (cartesian (F.tensor U κ l) i.1 i.2.1 i.2.2)

include h ht hk ha hl hs b η c d u dagger points in
theorem TensorMotion.strict :
    Tendsto (fun E => magnitude (tensorComponents F U κ l X) E / E^5)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,hb,hv⟩ := m.strict_vacuum h ht hk ha hl hs b η c d u
  apply magnitude_strict
  rintro ⟨i,j,k⟩
  obtain ⟨z⟩ := points i j k
  refine z.strict ?_ hc (hb i j k) (hv i j k)
  intro E he
  show star (X _ E) = X _ E
  rw [dagger _ E he,h.tensor ht hl]

include h ht hk ha hl hs b η c d u dagger points in
theorem TensorMotion.start {e₀ : ℝ} (he : 0 < e₀) :
    ∀ δ : ℝ, 0 < δ → ∃ e, 0 < e ∧ e ≤ e₀ ∧
      magnitude (tensorComponents F U κ l X) e ≤ δ * e^5 :=
  magnitude_start (m.strict h ht hk ha hl hs b η c d u dagger points) he

#print axioms XuGap.TensorMotion.strict
#print axioms XuGap.TensorMotion.start

end XuGap
