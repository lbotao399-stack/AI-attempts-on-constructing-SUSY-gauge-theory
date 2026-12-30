import LatticeDag.Energy
import LatticeDag.TwistedReal
import XuGap.ActualU2OriginalDenominator

/-!
# The leaves about the family of couplings, from estimates of the notes

`FamilyLeaves B` is about functions `e`, `u`, `H` that exist only after a choice of cutoffs. The notes prove estimates on the finite
lattices, uniform in the period and the cutoff, on one interval of couplings and on a complex disk around it. Here these estimates are the
core leaves. Two closed statements of analysis, `AnalyticMoment` and `FamilyAnalysis`, contain all limits, and `familyLeaves_of_core` proves
`FamilyLeaves` from them, on a slightly shorter interval of couplings.

The note is OA `overlap_vacuum_energy_zero_dec26.md` ("Vacuum energy").
-/

noncomputable section

open scoped Topology ENNReal
open MeasureTheory Filter Set LatticeGap LatticeDag.BoundsSplit
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeDag.Energy

/-! ## The data of the notes -/

/-- `Z_A` and `Z_P` at gluino mass 0, at the coupling `δ`, on the lattice `(i, N)`. -/
def ZA (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) : ℝ := ‖vac (massless (fam.tr δ)) i N‖
def ZP (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) : ℝ := (Magnetic.vacuum ((fam.tr δ).size i N) ((fam.tr δ).β i N) 0).re

/-- The data on the complex disk `|δ| < R`; in the notes `R = r₀/8` and `δ = x_* - x`. `w` is the scalar `u₀` that is taken out of both
partition functions, `F = D_{i,N}` and `FP = D^P_{i,N}` are the continuations of `e^{-w} Z_A`, `e^{-w} Z_P`, and `b` that of the bare coupling.
The interval of the family is `I = [0, R/8]` or a part of it. This fixes notation, it is not a leaf. -/
structure Disk (fam : CouplingFamily) where
  R : ℝ
  pos : 0 < R
  lo : 0 ≤ fam.lo
  hi : fam.hi ≤ R / 8
  w : ℝ → ℕ → ℕ → ℝ
  F : ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℂ → ℂ
  b : ℕ → ℕ → ℂ → ℂ
  F_eq : ∀ i N, ∀ δ ∈ fam.I, F i N δ = ((Real.exp (-w δ i N) * ZA fam δ i N : ℝ) : ℂ)
  FP_eq : ∀ i N, ∀ δ ∈ fam.I, FP i N δ = ((Real.exp (-w δ i N) * ZP fam δ i N : ℝ) : ℂ)
  b_eq : ∀ i N, ∀ δ ∈ fam.I, b i N δ = ((fam.tr δ).β i N : ℂ)

variable {fam : CouplingFamily}

/-- The side of the box; it is the same for all couplings. -/
abbrev Disk.L (_ : Disk fam) (i : ℕ) : ℝ := (fam.tr fam.lo).side i

/-! ## Core leaves -/

/-- **Leaf. Core.** Both partition functions are holomorphic on the disk and at most `e^{M V}`, uniformly in period and cutoff.
[First boxes (1); Vacuum energy, Lemma 1 (b)] -/
def PartitionSize (S : Disk fam) : Prop :=
  ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (S.F i N) (Metric.ball 0 S.R) ∧ DifferentiableOn ℂ (S.FP i N) (Metric.ball 0 S.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖S.F i N z‖ ≤ Real.exp (M * S.L i ^ 4) ∧ ‖S.FP i N z‖ ≤ Real.exp (M * S.L i ^ 4)

/-- **Leaf. Core.** For each lattice there is **one** real coupling at which `Z_A` is not small. It may depend on the lattice. [Division periods (3)] -/
def OnePoint (S : Disk fam) : Prop :=
  ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ S.R / 8 ∧ Real.exp (-(A * S.L i ^ 4)) ≤ ‖S.F i N y‖

/-- **Leaf. Core.** At a fixed period `Z_P ≤ Z_A` in the limit of zero spacing. [Vacuum energy, Lemma 2] -/
def TwistBound (S : Disk fam) : Prop :=
  ∀ i, ∀ δ ∈ fam.I, ∀ ε > 0, ∀ᶠ N in atTop, Real.exp (-S.w δ i N) * ZP fam δ i N ≤ Real.exp (-S.w δ i N) * ZA fam δ i N + ε

/-- **Leaf. Core.** In the first `k` boxes `Z_P` is not small. [Vacuum energy, Lemma 3] -/
def SmallBoxes (S : Disk fam) (k : ℕ) : Prop :=
  ∃ A : ℝ, ∀ i < k, ∀ N, ∀ δ ∈ fam.I, Real.exp (-A) ≤ Real.exp (-S.w δ i N) * ZP fam δ i N

/-- **Leaf. Core.** The bare coupling is holomorphic in `δ` with a bounded derivative. [Occupied trajectory (4), (6)] -/
def CouplingRate (S : Disk fam) : Prop :=
  ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (S.b i N) (Metric.ball 0 S.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖deriv (S.b i N) z‖ ≤ C

/-- **Leaf. Core.** The lattice of the box `i + k` at the coupling `δ` is that of the box `i`, with a cutoff that is `K` steps higher, at a
coupling `δ'` that is smaller by at most `C₁`. [Vacuum energy (15), (16); Division periods §§1, 2] -/
structure TwoBoxes (fam : CouplingFamily) (k K : ℕ) (C₁ : ℝ) : Prop where
  side : ∃ q > 1, ∀ i, (fam.tr fam.lo).side (i + k) = q * (fam.tr fam.lo).side i
  size : ∀ i N, (fam.tr fam.lo).size (i + k) N = (fam.tr fam.lo).size i (N + K)
  coupling : ∀ i N, ∀ δ ∈ Icc (fam.lo + C₁) fam.hi, ∃ δ' ∈ Icc (δ - C₁) δ, (fam.tr δ).β (i + k) N = (fam.tr δ').β i (N + K)

/-- The limits at one coupling and one period, along one sequence of cutoffs, with a positive limit of `Z_A` and of `Z_P / Z_A`. -/
structure LimitsAt (S : Disk fam) (δ : ℝ) (i : ℕ) (c : ℕ → ℕ) (H r e : ℝ) : Prop where
  pos : 0 < r
  vacuum : Tendsto (fun j => Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j)) atTop (𝓝 (Real.exp (-(S.L i ^ 4 * H))))
  ratio : Tendsto (fun j => ratio ((fam.tr δ).size i (c j)) ((fam.tr δ).β i (c j))) atTop (𝓝 r)
  energy : Tendsto (fun j => energy (fam.tr δ) i (c j)) atTop (𝓝 e)

/-- **Leaf. Core.** The energy density grows at most like a small power of `e^H`, uniformly in the period, the coupling and the sequence of cutoffs.
[Vacuum energy, Lemma 6 (b)] -/
def EnergyGrowth (S : Disk fam) : Prop :=
  ∀ η > 0, ∃ C : ℝ, ∀ i, ∀ δ ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r e, LimitsAt S δ i c H r e → |e| ≤ C * Real.exp (η * H)

/-- **Leaf. Core.** At bounded deficit the energy density is not negative in the limit of large periods, with the same uniformity.
[Vacuum energy, Lemma 7; Vacuum energy sign, Theorem 2] -/
def EnergyNonneg (S : Disk fam) : Prop :=
  ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r e, LimitsAt S δ i c H r e → H ≤ K → -e ≤ ε

/-- **Leaf. Routine.** On each finite lattice `Z_P ≥ 0`: the Pfaffian of P at mass 0 is not negative. [Vacuum energy §1; Measure §§1-3]
That it is real is proved (`Xi.vacuum_real`); for `Z_A` the same is proved upstream (`actualU2_original_denominator_positive`). -/
def FluxNonneg : Prop := ∀ (g : Geometry) (β : ℝ), 0 ≤ β → 0 ≤ (Magnetic.vacuum g.n β 0).re

/-! ## Two closed statements of analysis -/

/-- **Leaf. Routine. Closed: no lattice.** A holomorphic function with `|f| ≤ e^{MV}` on a disk and `|f| ≥ e^{-AV}` at one point near the centre is
rarely much smaller than `e^{-V}` on the real axis, uniformly in `V`. [Vacuum energy, Lemma 6 (a); Division target §1]
Proof: take out the zeros near the point (Jensen: at most `(M + A) V / log (3/2)`), use Harnack for the rest and the inequality of the means for the zeros.
The last step is merged (`originalU05DeficitFactorSource851`), the factorization is not. -/
def AnalyticMoment : Prop :=
  ∀ R > 0, ∀ M A : ℝ, ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ V > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) →
    (∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp (M * V)) → (∃ y : ℝ, |y| ≤ R / 8 ∧ Real.exp (-(A * V)) ≤ ‖f y‖) →
    ∫⁻ t in Icc (-(R / 8)) (R / 8), ENNReal.ofReal (Real.exp (θ * -(Real.log ‖f t‖ / V))) ≤ C

/-- Functions of a complex coupling, for each period and cutoff, and the ratio `q` as a function of the bare coupling. -/
structure Model where
  (R lo hi C₁ : ℝ)
  (k K : ℕ)
  V : ℕ → ℝ
  F : ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℂ → ℂ
  b : ℕ → ℕ → ℂ → ℂ
  q : ℕ → ℕ → ℝ → ℝ

namespace Model
variable (X : Model)

def rat (i N : ℕ) (δ : ℝ) : ℝ := X.q i N (X.b i N δ).re
def en (i N : ℕ) (δ : ℝ) : ℝ := -(3 / (4 * Real.pi ^ 2)) * logDeriv (X.q i N) (X.b i N δ).re / X.V i

/-- The limits at one point, as `LimitsAt`. -/
structure At (δ : ℝ) (i : ℕ) (c : ℕ → ℕ) (H r e : ℝ) : Prop where
  pos : 0 < r
  vacuum : Tendsto (fun j => (X.F i (c j) δ).re) atTop (𝓝 (Real.exp (-(X.V i * H))))
  ratio : Tendsto (fun j => X.rat i (c j) δ) atTop (𝓝 r)
  energy : Tendsto (fun j => X.en i (c j) δ) atTop (𝓝 e)

/-- The estimates, uniform in period and cutoff. -/
structure Good : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  lt : X.lo + X.C₁ < X.hi
  V : ∀ i, 0 < X.V i
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  point : ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖X.F i N y‖
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  small : ∃ A : ℝ, ∀ i < X.k, ∀ N, ∀ δ ∈ Icc X.lo X.hi, Real.exp (-A) ≤ (X.FP i N δ).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (X.b i N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖deriv (X.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re
  volume : ∃ Q > 1, ∀ i, X.V (i + X.k) = Q * X.V i
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  growth : ∀ η > 0, ∃ C : ℝ, ∀ i, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → |e| ≤ C * Real.exp (η * H)
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

/-- What `FamilyLeaves` asks, on the interval `[lo + C₁, hi]`. -/
structure Result (c : ℕ → ℕ) (e u ϰ H : ℕ → ℝ → ℝ) : Prop where
  vacuum : ∀ i, ∀ᵐ δ : ℝ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), Tendsto (fun j => (X.F i (c j) δ).re) atTop (𝓝 (Real.exp (-(X.V i * H i δ))))
  ratio : ∀ i, ∀ᵐ δ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), Tendsto (fun j => X.rat i (c j) δ) atTop (𝓝 (Real.exp (-(X.V i * u i δ))))
  energy : ∀ i, ∀ᵐ δ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), Tendsto (fun j => X.en i (c j) δ) atTop (𝓝 (e i δ))
  integrable : ∀ i, IntegrableOn (e i) (Icc (X.lo + X.C₁) X.hi) ∧ IntegrableOn (fun δ => ϰ i δ * e i δ) (Icc (X.lo + X.C₁) X.hi)
  rate : ∃ a > 0, ∃ b, ∀ i, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, a ≤ ϰ i δ ∧ ϰ i δ ≤ b
  slope : ∀ i, u i X.hi - u i (X.lo + X.C₁) = 4 * ∫ δ in Icc (X.lo + X.C₁) X.hi, ϰ i δ * e i δ
  meas : ∀ i, AEMeasurable (H i) (volume.restrict (Icc (X.lo + X.C₁) X.hi))
  rare : ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ∫⁻ δ in Icc (X.lo + X.C₁) X.hi, ENNReal.ofReal (Real.exp (θ * H i δ)) ≤ C
  volume : ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, |u i δ| ≤ ε

end Model

/-- **Leaf. Routine. Closed: no lattice.** The limits, the recursion in the volume and its result. [Vacuum energy §§4-7 without the estimates]
The steps of the proof are in `WANTED.md`. -/
def FamilyAnalysis : Prop := AnalyticMoment → ∀ X : Model, X.Good → ∃ c, StrictMono c ∧ ∃ e u ϰ H, X.Result c e u ϰ H

/-! ## The composition -/

/-- The family on the interval `[lo + C₁, hi]`, the `I'` of the note. -/
def cut (fam : CouplingFamily) {C₁ : ℝ} (h0 : 0 < C₁) (h : fam.lo + C₁ < fam.hi) : CouplingFamily where
  lo := fam.lo + C₁
  hi := fam.hi
  lt := h
  tr := fam.tr
  a_common := fam.a_common
  side_common := fam.side_common
  rate := by
    obtain ⟨c, hc, C, H⟩ := fam.rate
    exact ⟨c, hc, C, fun i N x hx y hy => H i N x ⟨by linarith [hx.1], hx.2⟩ y ⟨by linarith [hy.1], hy.2⟩⟩

theorem size_common (fam : CouplingFamily) (x y : ℝ) (i N : ℕ) : (fam.tr x).size i N = (fam.tr y).size i N := by
  have h := ((fam.tr x).lattice_side i N).trans ((congrFun (fam.side_common x y) i).trans ((fam.tr y).lattice_side i N).symm)
  rw [fam.a_common x y] at h
  exact_mod_cast mul_right_cancel₀ ((fam.tr y).a_pos N).ne' h

theorem ratio_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) : ratio n = ratio m := by
  subst h; rfl

theorem ZA_eq (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) :
    0 < ZA fam δ i N ∧ ZA fam δ i N = (denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0).re := by
  have p : 0 < (denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0).re :=
    XuGap.actualU2_original_denominator_positive ⟨(fam.tr δ).lattice i N, 1, one_pos, (fam.tr δ).β i N, (fam.tr δ).β_nonneg i N⟩
  have r : (denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0).im = 0 :=
    XuGap.actualU2_original_denominator_real ⟨(fam.tr δ).lattice i N, 1, one_pos, (fam.tr δ).β i N, (fam.tr δ).β_nonneg i N⟩
  have e : ZA fam δ i N = (denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0).re := by
    change ‖denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0‖ = _
    rw [show denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0 =
      (((denominator (n := (fam.tr δ).size i N) ((fam.tr δ).β i N) 0).re : ℝ) : ℂ) from Complex.ext rfl r, Complex.norm_real,
      Real.norm_of_nonneg p.le, Complex.ofReal_re]
  exact ⟨e ▸ p, e⟩

/-- The model of the lattice data. -/
def Disk.model (S : Disk fam) (k K : ℕ) (C₁ : ℝ) : Model where
  R := S.R
  lo := fam.lo
  hi := fam.hi
  C₁ := C₁
  k := k
  K := K
  V i := S.L i ^ 4
  F := S.F
  FP := S.FP
  b := S.b
  q i N := ratio ((fam.tr fam.lo).size i N)

section
variable (S : Disk fam) {k K : ℕ} {C₁ : ℝ}

theorem side_pos (δ : ℝ) (i : ℕ) : 0 < (fam.tr δ).side i := by
  rw [← (fam.tr δ).lattice_side i 0]
  have := ((fam.tr δ).lattice i 0).lower
  have := (fam.tr δ).a_pos 0
  positivity

theorem model_rat {δ : ℝ} (h : δ ∈ fam.I) (i N : ℕ) : (S.model k K C₁).rat i N δ = ratio ((fam.tr δ).size i N) ((fam.tr δ).β i N) := by
  change ratio ((fam.tr fam.lo).size i N) (S.b i N δ).re = _
  rw [S.b_eq i N δ h, Complex.ofReal_re, ratio_congr (size_common fam fam.lo δ i N)]

theorem model_en {δ : ℝ} (h : δ ∈ fam.I) (i N : ℕ) : (S.model k K C₁).en i N δ = energy (fam.tr δ) i N := by
  change -(3 / (4 * Real.pi ^ 2)) * logDeriv (ratio ((fam.tr fam.lo).size i N)) (S.b i N δ).re / S.L i ^ 4 = _
  rw [S.b_eq i N δ h, Complex.ofReal_re, ratio_congr (size_common fam fam.lo δ i N)]
  unfold energy Disk.L
  rw [fam.side_common fam.lo δ]

theorem model_F {δ : ℝ} (h : δ ∈ fam.I) (i N : ℕ) : ((S.model k K C₁).F i N δ).re = Real.exp (-S.w δ i N) * ZA fam δ i N := by
  change (S.F i N δ).re = _
  rw [S.F_eq i N δ h, Complex.ofReal_re]

theorem model_FP {δ : ℝ} (h : δ ∈ fam.I) (i N : ℕ) : ((S.model k K C₁).FP i N δ).re = Real.exp (-S.w δ i N) * ZP fam δ i N := by
  change (S.FP i N δ).re = _
  rw [S.FP_eq i N δ h, Complex.ofReal_re]

theorem model_at {δ : ℝ} (h : δ ∈ Ioo fam.lo fam.hi) {i : ℕ} {c : ℕ → ℕ} {H r e : ℝ} (a : (S.model k K C₁).At δ i c H r e) :
    LimitsAt S δ i c H r e where
  pos := a.pos
  vacuum := a.vacuum.congr fun _ => model_F S (Ioo_subset_Icc_self h) _ _
  ratio := a.ratio.congr fun _ => model_rat S (Ioo_subset_Icc_self h) _ _
  energy := a.energy.congr fun _ => model_en S (Ioo_subset_Icc_self h) _ _

/-- The lattice data satisfy the hypotheses of `FamilyAnalysis`. -/
theorem model_good (h0 : 0 < C₁) (h : fam.lo + C₁ < fam.hi) (size : PartitionSize S) (point : OnePoint S) (twist : TwistBound S)
    (small : SmallBoxes S k) (coupling : CouplingRate S) (boxes : TwoBoxes fam k K C₁) (growth : EnergyGrowth S) (sign : EnergyNonneg S)
    (flux : FluxNonneg) : (S.model k K C₁).Good where
  R := S.pos
  lo := S.lo
  hi := S.hi
  C₁ := h0
  lt := h
  V i := pow_pos (side_pos _ i) 4
  size := size
  point := point
  real i N δ hδ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (S.F i N δ).im = 0; rw [S.F_eq i N δ hδ, Complex.ofReal_im]
    · rw [model_F S hδ]; exact mul_pos (Real.exp_pos _) (ZA_eq fam δ i N).1
    · change (S.FP i N δ).im = 0; rw [S.FP_eq i N δ hδ, Complex.ofReal_im]
    · rw [model_FP S hδ]; exact mul_nonneg (Real.exp_pos _).le (flux ((fam.tr δ).lattice i N) _ ((fam.tr δ).β_nonneg i N))
    · change (S.b i N δ).im = 0; rw [S.b_eq i N δ hδ, Complex.ofReal_im]
  ratio i N δ hδ := by
    rw [model_rat S hδ, model_F S hδ, model_FP S hδ, mul_div_mul_left _ _ (Real.exp_pos _).ne', (ZA_eq fam δ i N).2]
    rfl
  twist i δ hδ ε hε := (twist i δ hδ ε hε).mono fun N hN => by rwa [model_F S hδ, model_FP S hδ]
  small := by
    obtain ⟨A, hA⟩ := small
    exact ⟨A, fun i hi N δ hδ => by rw [model_FP S hδ]; exact hA i hi N δ hδ⟩
  coupling := coupling
  rate := by
    obtain ⟨c, hc, C, H⟩ := fam.rate
    refine ⟨c, hc, fun i N x hx y hy hxy => ?_⟩
    change _ ≤ (S.b i N y).re - (S.b i N x).re
    rw [S.b_eq i N x hx, S.b_eq i N y hy]
    exact (H i N x hx y hy hxy).1
  volume := by
    obtain ⟨q, hq, H⟩ := boxes.side
    exact ⟨q ^ 4, one_lt_pow₀ hq (by norm_num), fun i => by change (fam.tr fam.lo).side (i + k) ^ 4 = _; rw [H, mul_pow]; rfl⟩
  same i N := ratio_congr (boxes.size i N)
  shift i N δ hδ := by
    have hl : fam.lo + C₁ ≤ δ := hδ.1
    obtain ⟨δ', h', e⟩ := boxes.coupling i N δ hδ
    have h1 : δ ∈ fam.I := ⟨by linarith, hδ.2⟩
    have h2 : δ' ∈ fam.I := ⟨by linarith [h'.1], h'.2.trans hδ.2⟩
    refine ⟨δ', h', ?_⟩
    change (S.b (i + k) N δ).re = (S.b i (N + K) δ').re
    rw [S.b_eq _ _ δ h1, S.b_eq _ _ δ' h2, Complex.ofReal_re, Complex.ofReal_re, e]
  growth η hη := by
    obtain ⟨C, hC⟩ := growth η hη
    exact ⟨C, fun i δ hδ c hc H r e a => hC i δ hδ c hc H r e (model_at S hδ a)⟩
  sign K ε hε := (sign K ε hε).mono fun i hi δ hδ c hc H r e a => hi δ hδ c hc H r e (model_at S hδ a)

end

/-- The core leaves about the family, for one choice `S` of the scalar and the continuations. -/
structure CoreLeaves (S : Disk fam) (k K : ℕ) (C₁ : ℝ) : Prop where
  size : PartitionSize S
  point : OnePoint S
  twist : TwistBound S
  small : SmallBoxes S k
  coupling : CouplingRate S
  boxes : TwoBoxes fam k K C₁
  growth : EnergyGrowth S
  sign : EnergyNonneg S

/-- **`BoxLimits`, `LargeDeficits`, `EnergySign` and `RatioVolume` together**, from the core leaves and the two closed statements. The scalar `w` of the
boxes is that of the notes, so the hypotheses about it in `final_of_family` can refer to `S.w`. -/
theorem familyLeaves_of_core (S : Disk fam) {k K : ℕ} {C₁ : ℝ} (h0 : 0 < C₁) (h : fam.lo + C₁ < fam.hi) (l : CoreLeaves S k K C₁)
    (flux : FluxNonneg) (moment : AnalyticMoment) (analysis : FamilyAnalysis) :
    ∃ B : Boxes (cut fam h0 h), B.w = S.w ∧ FamilyLeaves B := by
  have good := model_good S h0 h l.size l.point l.twist l.small l.coupling l.boxes l.growth l.sign flux
  obtain ⟨c, hc, e, u, ϰ, H, res⟩ := analysis moment _ good
  have sub : ∀ δ ∈ (cut fam h0 h).I, δ ∈ fam.I := fun δ hδ => ⟨by linarith [show fam.lo + C₁ ≤ δ from hδ.1], hδ.2⟩
  have mem : ∀ᵐ δ ∂volume.restrict (cut fam h0 h).I, δ ∈ fam.I := (ae_restrict_mem measurableSet_Icc).mono sub
  have V : ∀ δ i, S.L i ^ 4 = (fam.tr δ).side i ^ 4 := fun δ i => by rw [Disk.L, fam.side_common fam.lo δ]
  have lim : BoxLimits (fam := cut fam h0 h) ⟨c, hc, e, u, ϰ, H, S.w⟩ :=
    { vacuum := fun i => by
        filter_upwards [res.vacuum i, mem] with δ h1 h2
        have := h1.congr fun j => model_F S h2 i (c j)
        change Tendsto _ _ (𝓝 (Real.exp (-(S.L i ^ 4 * H i δ)))) at this
        rw [V δ i] at this
        exact this
      ratio := fun i => by
        filter_upwards [res.ratio i, mem] with δ h1 h2
        have := h1.congr fun j => model_rat S h2 i (c j)
        change Tendsto _ _ (𝓝 (Real.exp (-(S.L i ^ 4 * u i δ)))) at this
        rw [V δ i] at this
        exact this
      energy := fun i => by
        filter_upwards [res.energy i, mem] with δ h1 h2
        exact h1.congr fun j => model_en S h2 i (c j)
      integrable := res.integrable
      rate := res.rate
      slope := res.slope }
  -- the last two leaves at one coupling
  have at' : ∀ i, ∀ᵐ δ ∂volume.restrict (cut fam h0 h).I, δ ∈ Ioo fam.lo fam.hi ∧ LimitsAt S δ i c (H i δ) (Real.exp (-(S.L i ^ 4 * u i δ))) (e i δ) := by
    intro i
    have ne : ∀ᵐ δ ∂volume.restrict (cut fam h0 h).I, δ ≠ fam.hi := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [res.vacuum i, res.ratio i, res.energy i, ae_restrict_mem measurableSet_Icc, ne] with δ h1 h2 h3 h4 h5
    have h6 : δ ∈ Ioo fam.lo fam.hi := ⟨by linarith [show fam.lo + C₁ ≤ δ from h4.1], lt_of_le_of_ne h4.2 h5⟩
    exact ⟨h6, model_at S h6 (k := k) (K := K) (C₁ := C₁) ⟨Real.exp_pos _, h1, h2, h3⟩⟩
  refine ⟨⟨c, hc, e, u, ϰ, H, S.w⟩, rfl, lim, ⟨res.meas, res.rare, fun η hη => ?_⟩, fun K' ε hε => ?_, res.volume⟩
  · obtain ⟨C, hC⟩ := l.growth η hη
    exact ⟨C, fun i => (at' i).mono fun δ hδ => hC i δ hδ.1 c hc _ _ _ hδ.2⟩
  · filter_upwards [l.sign K' ε hε] with i hi
    exact (at' i).mono fun δ hδ hK => hi δ hδ.1 c hc _ _ _ hδ.2 hK

end LatticeDag.Energy
