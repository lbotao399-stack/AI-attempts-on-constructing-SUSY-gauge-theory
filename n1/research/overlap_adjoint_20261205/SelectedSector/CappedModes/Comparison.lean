import CappedModes.Stages

/-! Uniformity in the location and number of unrestricted insertions up to k. The unnormalized domination holds on every gauge event and retains the original physical spacing factors. -/
namespace XuGap.CappedModes
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
open MassPolynomial (series moment)
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
    (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → ∃ f : Slot n → ℂ,
      q.rows U i = smearedGluinoRow a f ∧ a^2 * length f ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "W" => BlockNoise.word lo even a ha β hβ q
local notation "base" => Z masslessTuning
local notation "price" => fun i => (ite (i ∈ s) (Real.sqrt a) 1) * B i

variable (k : ℕ) (hk : s.card ≤ k)
local notation "M" => total (n:=n) β (Real.sqrt a) k
local notation "P" => fraction (n:=n) β (Real.sqrt a) k
local notation "Q" => fun A : Config n => density β A (Real.sqrt a) k
local notation "rows" => ∏ i, B i

include b e

theorem row_product : 0 ≤ rows := by
  rw [← BalancedMass.product_price β lo even a ha hβ q B s]
  exact div_nonneg (MassPolynomial.rows_nonnegative β lo even a ha hβ q price s
    (fun A => BalancedMass.gluino_bound β A lo even a ha hβ q B s b)
    (fun A => BalancedMass.equation_bound β A lo even a ha hβ q B s e)) (by positivity)

include hk

theorem domination : ‖W U‖ ≤ Q U * rows := by
  have w := ModeProduct.point β U lo even a ha hβ q price s
    (fun A => BalancedMass.gluino_bound β A lo even a ha hβ q B s b)
    (fun A => BalancedMass.equation_bound β A lo even a ha hβ q B s e)
  have y := BalancedMass.product_price β lo even a ha hβ q B s
  rw [div_eq_iff (pow_pos (Real.sqrt_pos.mpr ha) _).ne',mul_comm] at y
  rw [y,← mul_assoc,ModeProduct.density,mul_assoc (gaugeDensity β U)] at w
  exact w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (slot _ _ _ _ hk) (gauge_density_nonnegative β U))
    (row_product β lo even a ha hβ q B s b e))

include r ha₁

theorem variation (E : Set (Config n)) :
    (∫ A in E, ‖W A‖ ∂law) ≤ (∫ A in E, Q A ∂law) * rows := by
  have i := BlockNoise.request_integrable lo even a ha β hβ q r
  have z := integrable (n:=n) β _ (Real.sqrt_pos.mpr ha) (by simpa using Real.sqrt_le_sqrt ha₁) k
  rw [← integral_mul_const]
  exact integral_mono i.norm.integrableOn (z.mul_const _).integrableOn
    (fun A => domination β A lo even a ha hβ q B s b e k hk)

theorem absolute : (∫ A, ‖W A‖ ∂law) ≤ M * rows := by
  simpa only [Measure.restrict_univ,total] using
    variation β lo even a ha ha₁ hβ q r B s b e k hk Set.univ

theorem physical :
    ‖actualU1SourceFunctional _ q‖ ≤ (M / base) * rows := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ A, W A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute β lo even a ha ha₁ hβ q r B s b e k hk)) hn.le

end

/-! One lower quantile suffices simultaneously for the absolute variation of all such bounded requests and the path forcing estimates. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
open MassPolynomial (series moment)
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
    (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → ∃ f : Slot n → ℂ,
      q.rows U i = smearedGluinoRow a f ∧ a^2 * length f ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "W" => BlockNoise.word lo even a ha β hβ q
local notation "base" => Z masslessTuning
local notation "price" => fun i => (ite (i ∈ s) (Real.sqrt a) 1) * B i

variable (k : ℕ) (hk : s.card ≤ k)
local notation "M" => total (n:=n) β (Real.sqrt a) k
local notation "P" => fraction (n:=n) β (Real.sqrt a) k
local notation "Q" => fun A : Config n => density β A (Real.sqrt a) k
local notation "rows" => ∏ i, B i
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ


variable (θ δ : ℝ) (hθ : 0 < θ) (w : θ ≤ 1) (hδ : 0 < δ) (margin : δ ≤ fraction (n:=n) β (Real.sqrt a) k θ)
local notation "C" => (δ * θ^k)⁻¹

include r ha₁ b e hk hθ w hδ margin

theorem normalized : (∫ A, ‖W A‖ ∂law) / base ≤ C * rows := by
  have d := sufficient β lo even _ (Real.sqrt_pos.mpr ha) (by simpa using Real.sqrt_le_sqrt ha₁)
    k θ δ hδ hθ w margin
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_right_comm]
  exact (absolute β lo even a ha ha₁ hβ q r B s b e k hk).trans
    (mul_le_mul_of_nonneg_right d (row_product β lo even a ha hβ q B s b e))

include L hE forced in
theorem crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / base ≤
      Real.exp (-t) * (C * rows) := by
  haveI := BlockNoise.finite n
  have i := (BlockNoise.request_integrable lo even a ha β hβ q r).norm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (normalized β lo even a ha ha₁ hβ q r B s b e k hk θ δ hθ w hδ margin)
    (Real.exp_pos _).le)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (BareBound.zero_mass β lo even).le
  refine le_trans (le_of_eq ?_) (PathMaximum.weighted L E hE forced i
    (fun _ => norm_nonneg _))
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)]))

end

/-! The finite partial sum bounds the common capped factor without an extra sum over source counts. The true capped factor may be much smaller. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GaugeMass MeasureTheory Filter
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ)
local notation "D" => overlap U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)

open MassPolynomial

variable (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
local notation "N" => (k+3)/2
local notation "m" => Real.sqrt a

include lo even ha ha₁

theorem coefficients (g : gaugeDensity β U ≠ 0) :
    envelope D m k ≤ Polynomial.eval a (truncate N (pf U)) := by
  rw [le_iff]
  intro j hj
  refine (BalancedMass.bound β U g lo even a ha ha₁ j).trans ?_
  rw [evaluate,evaluate]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun l _ _ => mul_nonneg (MassPolynomial.positive β U g lo even l) (pow_nonneg ha.le _))

theorem comparison : total (n:=n) β m k ≤ series (n:=n) β N a := by
  rw [total,← exchange β lo even N a]
  refine integral_mono (integrable β _ (Real.sqrt_pos.mpr ha)
    (by simpa using Real.sqrt_le_sqrt ha₁) k) ?_ ?_
  · simp only [evaluate,Finset.mul_sum,← mul_assoc]
    exact integrable_finsetSum _ (fun l _ => (MassPolynomial.integrable β lo even l).mul_const (a^l))
  intro A
  change density β A m k ≤ _
  rw [density]
  by_cases h : gaugeDensity β A = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (coefficients β A lo even k a ha ha₁ h)
    (gauge_density_nonnegative β A)

end

end
end XuGap.CappedModes
#print axioms XuGap.CappedModes.row_product
#print axioms XuGap.CappedModes.domination
#print axioms XuGap.CappedModes.variation
#print axioms XuGap.CappedModes.absolute
#print axioms XuGap.CappedModes.physical
#print axioms XuGap.CappedModes.normalized
#print axioms XuGap.CappedModes.crossing
#print axioms XuGap.CappedModes.coefficients
#print axioms XuGap.CappedModes.comparison
