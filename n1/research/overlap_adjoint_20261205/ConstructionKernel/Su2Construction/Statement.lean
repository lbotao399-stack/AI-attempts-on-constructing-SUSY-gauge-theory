import Su2Construction.Definitions
import XuGap.ActualU2APShiftPower
import SeaRoots.Law

/-! All statements use the original SU(2) cutoff, without any factorization
of the density through a pointwise inverse. The four-space prescription fixes
the boundary and order of limits only. No continuum theorem is assumed. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1WilsonFrameU01 ActualU2APShiftPower ActualU2GaugeMass

open SeaRoots ActualU1AdjointAlgebraU01 Equiv

/-- A01. Ordinary-trace spin character along any time axis, with equal sides. -/
structure Prescription : Prop where
  spin_boundary (d : Geometry) (μ : Fin 4) :
      (advancePerm (n := d.n) μ)^d.n = 1 ∧
      (∀ x : Site d.n, (∏ j ∈ Finset.range d.n, spinSeam (((advancePerm μ)^j) x) μ) = -1) ∧
      (shift (identityConfig d.n) μ)^d.n = -1 ∧ (-1:ℂ) ≠ 1
  nonempty_mesh : ∃ d : ℕ → Geometry, Tendsto (fun k => (d k).n) atTop atTop
  fixed_side (s : ℕ → ActualU1ResidualStage) (L : ℝ)
      (hL : ∀ j, ((s j).reference.geometry.n : ℝ) * (s j).reference.spacing = L)
      (hn : Tendsto (fun j => (s j).reference.geometry.n) atTop atTop)
      (hρ : Tendsto (fun j => (s j).rho) atTop (𝓝[>] 0)) :
      Tendsto (fun j => (s j).reference.spacing) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => (s j).mass) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => (s j).mass / (s j).reference.spacing) atTop (𝓝[>] 0)
  iterated_sides (s : ℕ → ℕ → ActualU1ResidualStage) (L : ℕ → ℝ)
      (hL : ∀ i j, ((s i j).reference.geometry.n : ℝ) * (s i j).reference.spacing = L i)
      (hTop : Tendsto L atTop atTop)
      (hn : ∀ i, Tendsto (fun j => (s i j).reference.geometry.n) atTop atTop)
      (hρ : ∀ i, Tendsto (fun j => (s i j).rho) atTop (𝓝[>] 0)) :
      Tendsto (fun p : ℕ × ℕ => (s p.1 p.2).reference.spacing)
        (atTop.curry atTop) (𝓝[>] 0) ∧
      Tendsto (fun p : ℕ × ℕ => (s p.1 p.2).mass) (atTop.curry atTop) (𝓝[>] 0) ∧
      Tendsto (fun p : ℕ × ℕ => ((s p.1 p.2).reference.geometry.n : ℝ) *
        (s p.1 p.2).reference.spacing) (atTop.curry atTop) atTop
  stage_at_side (d : Geometry) (L β : ℝ) (hL : 0 < L) (hβ : 0 ≤ β) :
      (∃ ρ : ℝ, 0 < ρ ∧ L / d.n * ρ ≤ 1) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → L / d.n * ρ ≤ 1 →
      ∃ s : ActualU1ResidualStage,
        s.reference.geometry = d ∧ s.reference.beta = β ∧
        s.reference.spacing = L / d.n ∧
        (s.reference.geometry.n : ℝ) * s.reference.spacing = L ∧ s.rho = ρ ∧
        s.mass = L / d.n * ρ ∧ 0 < s.Z.re ∧ s.Z.im = 0 ∧
        s.read 0 (fun _ j => Fin.elim0 j) = 1
  mass_range (d : ℕ → Geometry) (L : ℝ)
      (hd : Tendsto (fun j => (d j).n) atTop atTop)
      (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝[>] 0)) :
      ∀ᶠ j in atTop, 0 < ρ j ∧ L / (d j).n * ρ j ≤ 1
  residual_bound (s : ActualU1ResidualStage) :
      0 < s.Z.re ∧ s.Z.im = 0 ∧ s.Z ≠ 0 ∧
      s.read 0 (fun _ j => Fin.elim0 j) = 1 ∧ s.mass / s.reference.spacing = s.rho
  measured_residual (s : ActualU1ResidualStage)
      (Q : ActualU1FiniteSourceRequest s.reference) :
      measured s.reference s.mass Q (fun _ => 1) Set.univ = s.read Q.degree Q.rows

/-- A02. Full product domain and covariance on every admitted row and flag. -/
structure CompactGauge (r : FixedRegulator) (m : ℝ) : Prop where
  compact : CompactSpace r.gaugeConfig
  probability : IsProbabilityMeasure (linkMeasure r.geometry.n)
  full : (linkMeasure r.geometry.n).IsOpenPosMeasure
  positive_link : 0 < gaugeDensity r.beta (identityConfig r.geometry.n)
  product (g : Frames r.geometry.n) :
    MeasurePreserving (SeaRoots.gauge g) (linkMeasure r.geometry.n) (linkMeasure r.geometry.n)
  orientation (g : Frames r.geometry.n) : (orderedMatrix (star (frame g))).det = 1
  orthogonal (g : Frames r.geometry.n) : (star (frame g))ᵀ = frame g ∧ star (frame g) * frame g = 1
  action (g : Frames r.geometry.n) (U : r.gaugeConfig) :
    gaugeDensity r.beta (SeaRoots.gauge g U) = gaugeDensity r.beta U ∧
    turn g (majoranaMatrix U m) = majoranaMatrix (SeaRoots.gauge g U) m ∧
    vacuum (SeaRoots.gauge g U) m = vacuum U m
  collar_domain (U : r.gaugeConfig) :
      0 ≤ gaugeDensity r.beta U ∧
      (gaugeDensity r.beta U ≠ 0 →
        ∀ x μ ν, μ < ν → ‖(1:Mat2) - plaquette U x μ ν‖ < (1/120:ℝ)) ∧
      (U ∈ frontier {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0} →
        gaugeDensity r.beta U = 0) ∧
      ((∀ᶠ V in 𝓝 U, ‖slack (wilsonH V)‖ < 1) ∨
        (∀ᶠ V in 𝓝 U, gaugeDensity r.beta V = 0))
  closed_slack (U : r.gaugeConfig)
      (h : U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}) :
      ‖slack (wilsonH U)‖ ≤ (1023/1024 : ℝ)
  gauge_covered (g : Frames r.geometry.n) {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ) (hf : Covered r f) :
      Covered r (fun U j => f (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g))
  gauge_word (g : Frames r.geometry.n) {k : ℕ} (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0)
      (f : Fin k → r.slots → ℂ) :
      fieldWord (SeaRoots.gauge g U) m k (fun j => f j ᵥ* star (frame g)) =
        fieldWord U m k f
  gauge_density (g : Frames r.geometry.n) {k : ℕ} (U : r.gaugeConfig) (f : Fin k → r.slots → ℂ) :
      (gaugeDensity r.beta (SeaRoots.gauge g U) : ℂ) *
        fieldWord (SeaRoots.gauge g U) m k (fun j => f j ᵥ* star (frame g)) =
      (gaugeDensity r.beta U : ℂ) * fieldWord U m k f
  gauge_expectation (g : Frames r.geometry.n) {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      expectation r.beta m k (fun U j =>
          f (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g)) =
        expectation r.beta m k f
  gauge_tested (g : Frames r.geometry.n) {k : ℕ} (f F : r.gaugeConfig → Fin k → r.slots → ℂ)
      (c C : r.gaugeConfig → ℂ)
      (hf : ∀ U, gaugeDensity r.beta U ≠ 0 →
        F (SeaRoots.gauge g U) = fun j => f U j ᵥ* star (frame g))
      (hc : ∀ U, gaugeDensity r.beta U ≠ 0 → C (SeaRoots.gauge g U) = c U) :
      (∫ U, C U * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k (F U))
          ∂linkMeasure r.geometry.n) =
      ∫ U, c U * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U))
          ∂linkMeasure r.geometry.n
  gauge_measured (g : Frames r.geometry.n) (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
      (S : Set r.gaugeConfig) (hS : MeasurableSet S) :
      measured r m ⟨q.degree,fun U j => q.rows (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g)⟩
        (c ∘ SeaRoots.gauge g⁻¹) (SeaRoots.gauge g⁻¹ ⁻¹' S) = measured r m q c S
  gauge_field (g : Frames r.geometry.n) (f : r.slots → ℂ) :
      r.physicalFieldRow (f ᵥ* star (frame g)) =
        r.physicalFieldRow f ᵥ* star (frame g)
  gauge_equation (g : Frames r.geometry.n) (U : r.gaugeConfig) (f : r.slots → ℂ) :
      equationRow r.spacing m (SeaRoots.gauge g U) (f ᵥ* star (frame g)) =
        equationRow r.spacing m U f ᵥ* star (frame g)
  path_transport (g : Frames r.geometry.n) (U : r.gaugeConfig) (x : Site r.geometry.n) (p : List Step) :
      holonomy (SeaRoots.gauge g U) x p =
        fundamental (g x) * holonomy U x p * star (fundamental (g (p.foldl move x)))
  clover_transport (g : Frames r.geometry.n) (U : r.gaugeConfig) (x : Site r.geometry.n) (ρ σ : Fin 4) :
      clover (SeaRoots.gauge g U) x ρ σ =
        fundamental (g x) * clover U x ρ σ * star (fundamental (g x))
  curvature_transport (g : Frames r.geometry.n) (U : r.gaugeConfig) (x : Site r.geometry.n) (ρ σ : Fin 4) (i : Fin 3) :
      (curvatureCoord (SeaRoots.gauge g U) x ρ σ i : ℂ) =
        ∑ j, adMatrix (g x) i j * (curvatureCoord U x ρ σ j : ℂ)
  current_row (g : Frames r.geometry.n) (U : r.gaugeConfig) (x : Site r.geometry.n) (μ α : Fin 4) :
      supercurrentRow (SeaRoots.gauge g U) x μ α =
        supercurrentRow U x μ α ᵥ* star (frame g)
  trace_row (g : Frames r.geometry.n) (U : r.gaugeConfig) (x : Site r.geometry.n) (α : Fin 4) :
      curvatureTraceRow (SeaRoots.gauge g U) x α =
        curvatureTraceRow U x α ᵥ* star (frame g)
  row_algebra (g : Frames r.geometry.n) (U : r.gaugeConfig) (f v : r.gaugeConfig → r.slots → ℂ) (c : r.gaugeConfig → ℂ)
      (hf : f (SeaRoots.gauge g U) = f U ᵥ* star (frame g))
      (hv : v (SeaRoots.gauge g U) = v U ᵥ* star (frame g))
      (hc : c (SeaRoots.gauge g U) = c U) :
      c (SeaRoots.gauge g U) • f (SeaRoots.gauge g U) + v (SeaRoots.gauge g U) =
        (c U • f U + v U) ᵥ* star (frame g)

/-- A03. One real polynomial orientation over every supported component. -/
structure Orientation (r : FixedRegulator) (m : ℝ) : Prop where
  oriented (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
      Skew (orderedMatrix (majoranaMatrix U m)) ∧
      vacuum U 1 = 1 ∧
      Continuous (vacuum U) ∧
      (∀ t, conj (vacuum U t) = vacuum U t) ∧
      (∀ t, 0 < t → 0 < (vacuum U t).re) ∧
      (∀ t, 0 ≤ t → 0 ≤ (vacuum U t).re) ∧
      (∀ t, vacuum U (-t) = vacuum U t * Complex.I ^ modeCount r U)
  mass_continuity {k : ℕ} {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
      (hf : Covered r f) :
      Continuous (fun t => numerator r.beta t k f) ∧
      Continuous (fun t => denominator (n := r.geometry.n) r.beta t) ∧
      ContinuousOn (fun t => expectation r.beta t k f) (Set.Ici 0)
  positive_to_zero {k : ℕ} {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
      (hf : Covered r f) :
      Tendsto (fun t => expectation r.beta t k f) (𝓝[>] 0)
        (𝓝 (r.originalExpectation k f))

/-- A04. Zero modes, statistics and the full contact recurrence on the same rows. -/
structure OrderedSources (r : FixedRegulator) (m : ℝ) : Prop where
  physical (q : ActualU1FiniteSourceRequest r) : PhysicalList r q → InDomain r q
  saturation_all_masses (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
      let k := Module.finrank ℂ (LinearMap.ker (massive U m).mulVecLin)
      (∃ f : Fin k → r.slots → ℂ, fieldWord U m k f ≠ 0) ∧
      (∀ l (f : Fin l → r.slots → ℂ), fieldWord U m l f ≠ 0 → k ≤ l) ∧
      (∀ f : Fin k → r.slots → ℂ, fieldWord U m k f ≠ 0 ↔
        ∀ z : r.slots → ℂ, massive U m *ᵥ z = 0 → (∀ j, z ⬝ᵥ f j = 0) → z = 0)
  survives_in_the_integral (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
      ∃ f : Fin (modeCount r U) → r.slots → ℂ,
        seesModes r U f ∧
        coefficient r masslessTuning ⟨modeCount r U,fun _ => f⟩ U ≠ 0 ∧
        ∃ c : r.gaugeConfig → ℂ, Continuous c ∧
          0 < (measured r masslessTuning ⟨modeCount r U,fun _ => f⟩ c Set.univ).re
  detect_weighted (q : ActualU1FiniteSourceRequest r) (hq : InDomain r q) :
      (∃ U, coefficient r m q U ≠ 0) ↔
        0 < (measured r m q (fun U => conj (coefficient r m q U)) Set.univ).re
  measured_original (q : ActualU1FiniteSourceRequest r) :
      measured r m q (fun _ => 1) Set.univ = expectation r.beta m q.degree q.rows
  measured_integrable (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (hq : InDomain r q) (hc : Covered r c) :
      IntegrableOn (fun U => c U * coefficient r m q U) S (linkMeasure r.geometry.n)
  left_sign (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :
      (∫ U in S, c U * ((gaugeDensity r.beta U : ℂ) *
        leftSourceCoefficient U m q.degree (q.rows U) /
          denominator (n := r.geometry.n) r.beta m) ∂linkMeasure r.geometry.n) =
        (-1:ℂ)^(q.degree*(q.degree-1)/2) * measured r m q c S
  measured_permutation (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (σ : Perm (Fin q.degree)) :
      measured r m (reorderSource r q σ) c S = orientation σ * measured r m q c S
  measured_repeat (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (i j : Fin q.degree) (e : i ≠ j)
      (h : ∀ U, gaugeDensity r.beta U ≠ 0 → q.rows U i = q.rows U j) :
      measured r m q c S = 0
  measured_degree (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (h : ¬ Even q.degree ∨ slotCount r.geometry.n < q.degree) :
      measured r m q c S = 0
  withEquation_domain (q : ActualU1FiniteSourceRequest r) (u g : SourceRow r) (hq : InDomain r q) (hu : Covered r u) (hg : Covered r g) :
      InDomain r (withEquation r m q u g)
  measured_equation (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (u g : SourceRow r) (hq : InDomain r q) (hc : Covered r c)
      (hu : Covered r u) (hg : Covered r g) :
      measured r m (withEquation r m q u g) c S =
        measured r m q (paired r c u g) S -
          ∑ j, measured r m (replaceSource r q u j) (paired r c (fun U => q.rows U j) g) S
  measured_slot (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) {k : ℕ}
      (F : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) (i : Fin (k+2)) (g : SourceRow r) (he : ∀ U, F U i = equationRow r.spacing m U (g U))
      (hF : InDomain r ⟨k+2,F⟩) (hc : Covered r c) (hg : Covered r g) :
      measured r m ⟨k+2,F⟩ c S =
        orientation (slotMove i) *
          (measured r m (earlier r F i) (paired r c (partner r F i) g) S -
            ∑ j, measured r m (replaceSource r (earlier r F i) (partner r F i) j)
              (paired r c (fun U => (earlier r F i).rows U j) g) S)
  separated_slot (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) {k : ℕ}
      (F : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) (i : Fin (k+2)) (g : SourceRow r) (he : ∀ U, F U i = equationRow r.spacing m U (g U))
      (h : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ j, j ≠ i → Apart r (g U) (F U j)) :
      measured r m ⟨k+2,F⟩ c S = 0
  physical_pair (v w : r.slots → ℂ) :
      measured r m (withEquation r m (emptyRequest r)
        (fun _ => r.physicalFieldRow v) (fun _ => w)) (fun _ => 1) Set.univ =
          (r.spacing:ℂ)^4 * ((w ᵥ* (-charge)) ⬝ᵥ v)

/-- A05. Direct finite-matrix alternative, with the full original density in both integrals. -/
structure FullWeight (r : FixedRegulator) (m : ℝ) : Prop where
  slots : slotCount r.geometry.n = 12 * r.geometry.n ^ 4
  finite_coefficient (k : ℕ)
      (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      expectation r.beta m k f =
        (∫ U, (gaugeDensity r.beta U : ℂ) *
          expandedWord (slotCount r.geometry.n) k (orderedMatrix (majoranaMatrix U m))
            (fun j i => f U j ((slotOrder r.geometry.n).symm i)) ∂linkMeasure r.geometry.n) /
        (∫ U, (gaugeDensity r.beta U : ℂ) *
          expandedWord (slotCount r.geometry.n) 0 (orderedMatrix (majoranaMatrix U m))
            (fun j => Fin.elim0 j) ∂linkMeasure r.geometry.n)
  spectral_kernel (U : r.gaugeConfig)
      (h : gaugeDensity r.beta U ≠ 0) :
      (∀ i : r.slots, (1/4:ℝ) ≤ ((actual_wilson_hermitian U).eigenvalues i)^2) ∧
      Summable (fun j : ℕ => (signCoeff j : ℂ) • (slack (wilsonH U))^j) ∧
      majoranaMatrix U m =
        charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) • ((1/2:ℂ) •
          (1 + chir * ActualU1PolaritySpectralU01.spec
            (actual_wilson_hermitian U).eigenvectorUnitary.val
            (fun i => if 0 < (actual_wilson_hermitian U).eigenvalues i then 1 else -1))))

/-- A06. Auxiliary sign approximation at fixed lattice, including gauge integration. -/
structure AuxiliaryRemoval (r : FixedRegulator) (m : ℝ) : Prop where
  remove_polynomial {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
      (hf : Covered r f) :
      (∀ L : ℕ, Integrable (fun U => (gaugeDensity r.beta U : ℂ) *
        orderedWord (slotCount r.geometry.n) k (orderedMatrix (partialKernel L U m))
          (orderRows (f U))) (linkMeasure r.geometry.n)) ∧
      Tendsto (fun L => partialNumerator r m L f) atTop (𝓝 (numerator r.beta m k f))
  remove_before_division {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
      (hf : Covered r f) :
      (∀ᶠ L in atTop, partialNumerator r m L (k := 0) (fun _ j => Fin.elim0 j) ≠ 0) ∧
      Tendsto (fun L => partialNumerator r m L f /
        partialNumerator r m L (k := 0) (fun _ j => Fin.elim0 j)) atTop
          (𝓝 (expectation r.beta m k f))

/-- A07. Integrable joint vacuum, strictly positive even at zero mass. -/
structure Normalization (r : FixedRegulator) (m : ℝ) : Prop where
  partition_law :
      Integrable (fun U : r.gaugeConfig => (gaugeDensity r.beta U : ℂ) * vacuum U m)
        (linkMeasure r.geometry.n) ∧
      (denominator (n := r.geometry.n) r.beta m).im = 0 ∧
      0 < (denominator (n := r.geometry.n) r.beta m).re ∧
      expectation (n := r.geometry.n) r.beta m 0 (fun _ j => Fin.elim0 j) = 1
  coefficient_normalized (k : ℕ)
      (f : r.gaugeConfig → Fin k → r.slots → ℂ) (hf : Covered r f) :
      Integrable (fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U) /
          denominator (n := r.geometry.n) r.beta m) (linkMeasure r.geometry.n) ∧
      expectation r.beta m k f * denominator (n := r.geometry.n) r.beta m =
        numerator r.beta m k f ∧
      expectation r.beta m k f =
        ∫ U, (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U) /
          denominator (n := r.geometry.n) r.beta m ∂linkMeasure r.geometry.n
  compact_floor (M : ℝ) (hM : 0 ≤ M) :
      ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Icc 0 M, b ≤
        (denominator (n := r.geometry.n) r.beta t).re

/-- All finite conclusions at the very same spacing, mass, link law and source convention. -/
structure FiniteStage (r : FixedRegulator) (m : ℝ) : Prop where
  spin : ∀ μ, (advancePerm (n := r.geometry.n) μ)^r.geometry.n = 1 ∧
    (∀ x : Site r.geometry.n, (∏ j ∈ Finset.range r.geometry.n,
      spinSeam (((advancePerm μ)^j) x) μ) = -1) ∧
    (shift (identityConfig r.geometry.n) μ)^r.geometry.n = -1 ∧ (-1:ℂ) ≠ 1
  gauge : CompactGauge r m
  skew : Orientation r m
  sources : OrderedSources r m
  weight : FullWeight r m
  cutoff : AuxiliaryRemoval r m
  vacuum : Normalization r m

/-- The residual and massless readings are specializations of one universal statement. -/
def FiniteConstruction : Prop :=
  Prescription ∧ (∀ r m, 0 ≤ m → FiniteStage r m) ∧
  (∀ r, OriginalFiniteLaws r ∧ FiniteStage r masslessTuning) ∧
  (∀ s : ActualU1ResidualStage, FiniteStage s.reference s.mass ∧
    ∀ q, measured s.reference s.mass q (fun _ => 1) Set.univ = s.read q.degree q.rows)

end XuGap.Su2Construction
end
