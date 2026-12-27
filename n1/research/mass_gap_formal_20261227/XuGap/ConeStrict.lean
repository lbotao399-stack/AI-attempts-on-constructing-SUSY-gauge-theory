import XuGap.ConeBand

/-!
# The strict vacuum estimate for the real tensor with no exclusion of lightlike momenta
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

include h ht hk ha hl hs b η c d u in
theorem TensorMotion.strict_vacuum :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ i j k : Fin 4, ∀ E : ℝ, 0 < E → E ≤ 1/8 →
        ‖X (cartesian (F.tensor U κ l) i j k) E‖ ≤ C * E^5) ∧
      ∀ i j k : Fin 4,
        Tendsto (fun E => ‖X (cartesian (F.tensor U κ l) i j k) E o‖ / E^5)
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,hb,hv⟩ := m.real_bound h ht hk ha hl centerRing centerRing_zero
  have tail (i j k : Fin 4) (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) :
      Tendsto (T.innerCut (X (cartesian (F.tensor U κ l) i j k)) E) atTop (𝓝 0) :=
    PointMultiplet.tensor_submodule (F := F) (Z := vanishingReads T X E)
      (m.first.vanishing he (by linarith)) U κ l i j k
  have bound (i j k : Fin 4) (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) (s : ℝ)
      (hp : 0 < s) (hl' : s ≤ 1) := hb i j k E he hu s hp (hl'.trans hs)
  refine ⟨8/7*C,by positivity,fun i j k _ => (u i j k).bound (tail i j k) (bound i j k) hc,?_⟩
  intro i j k
  have g := (u i j k).strict (tail i j k) (bound i j k) hc
    (fun _ he => m.joint.contract he) (fun s hp hu => hv i j k s hp (hu.trans hs))
  refine g.congr' ?_
  filter_upwards [low_energy] with E he
  obtain ⟨y⟩ := d E he.1 he.2
  rw [b.tensor_fixed η c m.vacuum he.1 (by linarith [he.2]) y (h.both ht hk ha) hl i j k]

#print axioms XuGap.TensorMotion.strict_vacuum

end XuGap
