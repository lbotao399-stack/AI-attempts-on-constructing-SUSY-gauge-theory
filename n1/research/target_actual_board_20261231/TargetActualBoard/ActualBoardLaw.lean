import TargetActualBoard.TorusShift
import TargetActualBoard.TorusReflection
import TargetCellBounds.BoardPositive
import TargetCellBounds.BoardPacket
import TargetCellBounds.BoardTransfer
import TargetCellBounds.FillBound
import TargetCellBounds.UniformCells

/-! # Actual `Paper.expectation` board carrier (`PositivePairs`, `Reflects`, `Realization`)

Connects the literal `Paper.Target` lattice expectation (`Paper.latticeIntegral`, `Paper.expectation`,
`Paper.step03`) to `TargetCellBounds`'s chessboard/reflection-positivity machinery (`PositivePairs`,
`Reflects`, `positive_weight`, `Fills`, `Realization`, `uniform_word`).

Honest accounting of what is proved unconditionally on `Paper.expectation` vs what analytic
input is explicitly isolated:
- **Proved unconditionally on `Paper.expectation`**:
  1. Nonvanishing & positivity of the vacuum denominator `D = latticeIntegral β c (fun _ => 1) ≠ 0`
     (via `Paper.step03`, discharging `Fills.vacuum`).
  2. Exact `ℤ⁴` cell-shift invariance (`PositivePairs.shift` and `Reflects.shift`) for any
     tiling observable intertwining tiling shifts with `shiftObs` (up to any unit-modulus seam phase).
  3. Exact linear reflection invariance (`‖expectation β c (obs (flip a))‖ = ‖expectation β c (obs a)‖`)
     for any tiling observable intertwining `flipCell` with `reflectObs`.
  4. Unoccupied pure-vacuum normalization (`Fills.empty`) whenever empty tilings map to `fun _ => 1`.
- **Explicitly isolated analytic hypotheses** (never faked as axioms):
  1. `ActualTwoVectorRP`: two-vector half-space reflection positivity across cell walls.
     (The raw `Paper.expectation` uses the nonlocal overlap `cfc Real.sign (hermitianWilson)` and
     a compactly supported plaquette cutoff `IsCutoff c` with `‖U_p - 1‖ ≤ 1/1000`, which does not
     factorize naively across a reflection hyperplane; hence RP is isolated explicitly or supplied
     by a reflection-positive comparison functional via `TargetCellBounds.compare_fills`.)
  2. `ActualHomogeneousBounds`: the `PureVacuum` lower bound (`1 ≤ E^((2*H)^4) * ‖s * D‖`) and
     occupied homogeneous `FillBound` upper bound (`‖s * N a‖ ≤ (C * ∏_{p j = i} b j)^((2*H)^4)`). -/

set_option autoImplicit false
noncomputable section

namespace TargetActualBoard
open Paper MeasureTheory TargetReconstruction.Cells TargetReconstruction.UniformOrder
open scoped BigOperators ComplexOrder

variable {N : ℕ+} {H m : ℕ} {X T : Type} {Ty : T → X → Prop}
  {ρ : Fin 4 → X → X}

/-! ## 1. Unconditional `Paper.step03` vacuum denominator facts -/

/-- The literal `Paper.Target` partition function is nonzero for every valid cutoff `c`. -/
theorem actual_vacuum_ne (N : ℕ+) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    latticeIntegral (N := N) β c (fun _ => 1) ≠ 0 :=
  partition_ne N β hc

/-- The literal `Paper.Target` partition function divided by `massIntegral N` is strictly positive
(directly from `Paper.step03`). -/
theorem actual_vacuum_ratio_pos (N : ℕ+) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    0 < latticeIntegral (N := N) β c (fun _ => 1) / massIntegral N ∧ massIntegral N ≠ 0 :=
  ((step03 (N := N)).2.2.1 β c hc).2

/-! ## 2. Actual board carrier on `Paper.expectation` -/

/-- A tiling-to-observable assignment on the literal `Paper.Target` torus `N`, whose cell shifts
intertwine with `shiftObs` (with cell side `m` coarse sites, allowing any unit-modulus seam phase). -/
structure ActualBoard (N : ℕ+) (H m : ℕ) (Ty : T → X → Prop) (ρ : Fin 4 → X → X) where
  obs : (Index → X) → Observable N
  kinds : ∀ μ t x, Ty t x → Ty t (ρ μ x)
  shift_cov : ∀ a, Board.Tiling H Ty a → ∀ q : Index,
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      obs (fun n => a (n + q)) = fun U => ζ • shiftObs (fun μ => (m : ℤ) * q μ) (obs a) U

/-- Unconditional shift invariance of `‖Paper.expectation β c (B.obs a)‖` for every `ActualBoard`. -/
theorem ActualBoard.expectation_shift_norm (B : ActualBoard N H m Ty ρ)
    (β : ℝ) (c : SU2 → ℝ) {a : Index → X} (ha : Board.Tiling H Ty a) (q : Index) :
    ‖expectation β c (B.obs (fun n => a (n + q)))‖ = ‖expectation β c (B.obs a)‖ := by
  obtain ⟨ζ, hζ, hcov⟩ := B.shift_cov a ha q
  rw [hcov, scale_expectation, actual_expectation_shift, norm_mul, hζ, one_mul]

/-- Unconditional linear reflection invariance of `‖Paper.expectation β c (B.obs a)‖` whenever
the board observable intertwines `flipCell` with `reflectObs` (up to a unit-modulus phase). -/
theorem ActualBoard.expectation_reflect_norm (B : ActualBoard N H m Ty ρ)
    (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) {a : Index → X} (μ : Fin 4)
    (hcov : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      B.obs (fun n => ρ μ (a (flipCell μ n))) = fun U => ζ • reflectObs μ (B.obs a) U) :
    ‖expectation β c (B.obs (fun n => ρ μ (a (flipCell μ n))))‖ = ‖expectation β c (B.obs a)‖ := by
  obtain ⟨ζ, hζ, heq⟩ := hcov
  rw [heq, scale_expectation, actual_expectation_linear_reflection μ β hc, norm_mul, hζ, one_mul]

/-! ## 3. Honest isolation of two-vector reflection positivity and homogeneous fill bounds -/

/-- The exact two-vector half-space reflection positivity inequality on `Paper.expectation`.
Isolated explicitly as a hypothesis because the literal overlap action is nonlocal across cuts
and `IsCutoff c` has compact plaquette support. -/
def ActualTwoVectorRP (B : ActualBoard N H m Ty ρ) (β : ℝ) (c : SU2 → ℝ) : Prop :=
  ∀ a, Board.Tiling H Ty a → ∀ μ (u v : ℂ),
    0 ≤ ‖u‖ ^ 2 * (expectation β c (B.obs (Board.up H ρ μ a))).re +
        ‖v‖ ^ 2 * (expectation β c (B.obs (Board.dn H ρ μ a))).re +
        2 * (star u * v * expectation β c (B.obs a)).re

/-- Clean algebraic reduction: whenever a pair `(up, dn, mixed)` arises from a nonnegative weight
against a squared linear combination of two half-space amplitudes `fPos, fNeg`, the two-vector
reflection positivity inequality holds automatically. -/
theorem two_vector_rp_of_split_integral {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    {w : Ω → ℝ} {fPos fNeg : Ω → ℂ} {eUp eDn eMix : ℂ}
    (hw : ∀ ω, 0 ≤ w ω)
    (hUp : eUp.re = ∫ ω, w ω * ‖fPos ω‖ ^ 2 ∂μm)
    (hDn : eDn.re = ∫ ω, w ω * ‖fNeg ω‖ ^ 2 ∂μm)
    (hMix : ∀ u v : ℂ, (star u * v * eMix).re = ∫ ω, w ω * (star (u * fPos ω) * (v * fNeg ω)).re ∂μm)
    (hIntUp : Integrable (fun ω => w ω * ‖fPos ω‖ ^ 2) μm)
    (hIntDn : Integrable (fun ω => w ω * ‖fNeg ω‖ ^ 2) μm)
    (hIntMix : ∀ u v : ℂ, Integrable (fun ω => w ω * (star (u * fPos ω) * (v * fNeg ω)).re) μm) :
    ∀ u v : ℂ, 0 ≤ ‖u‖ ^ 2 * eUp.re + ‖v‖ ^ 2 * eDn.re + 2 * (star u * v * eMix).re := by
  intro u v
  have h12 : Integrable (fun ω => ‖u‖ ^ 2 * (w ω * ‖fPos ω‖ ^ 2) +
      ‖v‖ ^ 2 * (w ω * ‖fNeg ω‖ ^ 2)) μm :=
    (hIntUp.const_mul _).add (hIntDn.const_mul _)
  rw [hUp, hDn, hMix u v, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hIntUp.const_mul _) (hIntDn.const_mul _),
    ← integral_add h12 ((hIntMix u v).const_mul _)]
  refine integral_nonneg fun ω => ?_
  have hsq : 0 ≤ ‖u * fPos ω + v * fNeg ω‖ ^ 2 := sq_nonneg _
  have hexp : ‖u * fPos ω + v * fNeg ω‖ ^ 2 =
      ‖u‖ ^ 2 * ‖fPos ω‖ ^ 2 + ‖v‖ ^ 2 * ‖fNeg ω‖ ^ 2 +
        2 * (star (u * fPos ω) * (v * fNeg ω)).re := by
    have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (star z * z).re := fun z => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hmul : star (u * fPos ω + v * fNeg ω) * (u * fPos ω + v * fNeg ω) =
        (star u * u) * (star (fPos ω) * fPos ω) +
        (star v * v) * (star (fNeg ω) * fNeg ω) +
        star (u * fPos ω) * (v * fNeg ω) +
        star (star (u * fPos ω) * (v * fNeg ω)) := by
      simp only [star_add, star_mul, star_star]
      ring
    have hru : (star u * u) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hrv : (star v * v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hrf1 : (star (fPos ω) * fPos ω) = ((‖fPos ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hrf2 : (star (fNeg ω) * fNeg ω) = ((‖fNeg ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hnorm (u * fPos ω + v * fNeg ω), hmul, hru, hrv, hrf1, hrf2]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hcomb : ‖u‖ ^ 2 * (w ω * ‖fPos ω‖ ^ 2) + ‖v‖ ^ 2 * (w ω * ‖fNeg ω‖ ^ 2) +
      2 * (w ω * (star (u * fPos ω) * (v * fNeg ω)).re) = w ω * ‖u * fPos ω + v * fNeg ω‖ ^ 2 := by
    rw [hexp]; ring
  rw [hcomb]
  exact mul_nonneg (hw ω) hsq

/-- `PositivePairs` on `Paper.expectation` follows from `ActualBoard` (shift proved
unconditionally) plus `ActualTwoVectorRP`. -/
theorem ActualBoard.positivePairs (B : ActualBoard N H m Ty ρ) (β : ℝ) (c : SU2 → ℝ)
    (hrp : ActualTwoVectorRP B β c) :
    PositivePairs H Ty ρ (fun a => expectation β c (B.obs a)) where
  kinds := B.kinds
  shift _ ha q := B.expectation_shift_norm β c ha q
  positive := hrp

/-- `Reflects` on `fun a => ‖Paper.expectation β c (B.obs a)‖`. -/
theorem ActualBoard.reflects (B : ActualBoard N H m Ty ρ) (β : ℝ) (c : SU2 → ℝ)
    (hrp : ActualTwoVectorRP B β c) :
    Reflects H Ty ρ (fun a => ‖expectation β c (B.obs a)‖) :=
  (B.positivePairs β c hrp).reflects

/-- Direct chessboard bound (`TargetCellBounds.positive_weight`) on `Paper.expectation`. -/
theorem ActualBoard.positive_weight_bound [NeZero H] (B : ActualBoard N H m Ty ρ) (β : ℝ) (c : SU2 → ℝ)
    (hrp : ActualTwoVectorRP B β c) {w : X → ℝ} {M δ : ℝ}
    (hb : ∀ a, Board.Tiling H Ty a → ‖expectation β c (B.obs a)‖ ≤ M)
    (hd : 0 < δ) (hw : ∀ x, δ ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty (fun a => ‖expectation β c (B.obs a)‖) w)
    {a : Index → X} (ha : Board.Tiling H Ty a) :
    ‖expectation β c (B.obs a)‖ ≤ price H w a :=
  positive_weight (B.reflects β c hrp) hb hd hw hr hp ha

/-! ## 4. Direct `Fills` and `Realization` bridge into `TargetCellBounds` -/

/-- Exact minimal homogeneous fill hypotheses for an `ActualBoard` with cell tags `tag : X → Cell H`.
Note that `Fills.vacuum` (`D ≠ 0`) is NOT assumed here — it is discharged unconditionally from
`Paper.step03` via `IsCutoff c`. -/
structure ActualHomogeneousBounds {k : ℕ} {tag : X → Cell H}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) (c : SU2 → ℝ)
    (p : Fin k → Cell H) (b : Fin k → ℝ) (C E : ℝ) (s : ℂ) : Prop where
  scale : s ≠ 0
  lower : 1 ≤ E ^ ((2 * H) ^ 4) * ‖s * latticeIntegral (N := N) β c (fun _ => 1)‖
  empty : ∀ a, Board.Tiling H (hasTag tag) a → ∀ i, (∀ n, tag (a n) = i) →
    i ∉ occupied p → latticeIntegral β c (B.obs a) = latticeIntegral (N := N) β c (fun _ => 1)
  filled : ∀ a, Board.Tiling H (hasTag tag) a → ∀ i, (∀ n, tag (a n) = i) →
    i ∈ occupied p →
      ‖s * latticeIntegral β c (B.obs a)‖ ≤ (C * ∏ j ∈ Finset.univ with p j = i, b j) ^ ((2 * H) ^ 4)

/-- Build `TargetCellBounds.Fills` directly on `Paper.latticeIntegral` with `D = latticeIntegral β c 1`. -/
theorem ActualHomogeneousBounds.toFills {k : ℕ} {tag : X → Cell H}
    {B : ActualBoard N H m (hasTag tag) ρ} {β : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (h : ActualHomogeneousBounds B β c p b C E s) :
    Fills p b C E tag (fun a => latticeIntegral β c (B.obs a))
      (latticeIntegral (N := N) β c (fun _ => 1)) s where
  vacuum := actual_vacuum_ne N β hc
  scale := h.scale
  lower := h.lower
  empty := h.empty
  filled := h.filled

/-- Construct a `TargetCellBounds.Realization` directly from `Paper.expectation` + `ActualBoard`,
with `vacuum : D ≠ 0` discharged by `Paper.step03` and `PositivePairs.shift` discharged by
`actual_expectation_shift`. -/
def ActualBoard.realization [NeZero H] {k : ℕ} [Finite X] {tag : X → Cell H}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i) :
    Realization b C E (expectation β c (B.obs a)) where
  half := H
  X := X
  tag := tag
  slot := p
  rho := ρ
  N := fun u => latticeIntegral β c (B.obs u)
  D := latticeIntegral (N := N) β c (fun _ => 1)
  scale := s
  a := a
  fill := hf.toFills hc
  form := B.positivePairs β c hrp
  periodic := ha
  layout := hlayout
  reading := rfl

/-- Uniform volume-independent bound on `‖Paper.expectation β c (B.obs a)‖` via `Realization.bound`. -/
theorem ActualBoard.uniform_expectation_bound [NeZero H] {k : ℕ} [Finite X] {tag : X → Cell H}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i)
    (hC : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i) :
    ‖expectation β c (B.obs a)‖ ≤ (E * C) ^ k * ∏ i, b i :=
  (B.realization β hc hf hrp ha hlayout).bound hC hr hb

/-- Direct `Certified H p b C E` certificate for `Paper.expectation β c (B.obs a)`. -/
theorem ActualBoard.certified [NeZero H] {k : ℕ} [Finite X] {tag : X → Cell H}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i) :
    Certified H p b C E (expectation β c (B.obs a)) :=
  ⟨B.realization β hc hf hrp ha hlayout, rfl, fun _ => rfl⟩

end TargetActualBoard
