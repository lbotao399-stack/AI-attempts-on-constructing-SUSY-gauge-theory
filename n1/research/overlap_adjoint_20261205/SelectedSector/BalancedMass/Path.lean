import BalancedMass.Integrated

/-! The finite coefficient bound controls every mixed massless request and its absolute crossing variation. -/
namespace XuGap.BalancedMass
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
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (k : ℕ)
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
    (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → length (q.rows U i) ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "W" => BlockNoise.word lo even a ha β hβ q
local notation "cost" => (∏ i, B i) / (Real.sqrt m)^s.card
local notation "base" => Z masslessTuning
local notation "part" => series (n:=n) β ((s.card+3)/2) m
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include r b e hm u

theorem absolute : (∫ A, ‖W A‖ ∂law) ≤ part * cost := by
  refine (ModeProduct.absolute β lo even a ha hβ q r B s b e).trans ?_
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (integrated β lo even m hm u s.card)
    (MassPolynomial.rows_nonnegative β lo even a ha hβ q B s b e)

theorem source : ‖actualU1SourceFunctional _ q‖ ≤ part * cost / base := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ A, W A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute β lo even m hm u a ha hβ q r B s b e)) hn.le

include L hE forced in
theorem crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / base ≤
      Real.exp (-t) * (part * cost) / base := by
  refine (ModeProduct.crossing β lo even a ha hβ q r B s b e L E hE forced).trans ?_
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (BareBound.zero_mass β lo even).le
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (integrated β lo even m hm u s.card)
    (MassPolynomial.rows_nonnegative β lo even a ha hβ q B s b e)

end

/-! Set the comparison mass equal to the lattice spacing. The square root cancels at every unrestricted smeared gluino insertion. -/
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
local notation "part" => series (n:=n) β ((s.card+3)/2) a
local notation "price" => fun i => (ite (i ∈ s) (Real.sqrt a) 1) * B i

omit [NeZero n] in
theorem product_price : (∏ i, price i) / (Real.sqrt a)^s.card = ∏ i, B i := by
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  simp only [show Finset.univ.filter (fun i => i ∈ s) = s by ext; simp,Finset.prod_const]
  exact mul_div_cancel_left₀ _ (pow_pos (Real.sqrt_pos.mpr ha) _).ne'

omit [NeZero n] in
include b in
theorem gluino_bound (i : Fin q.degree) (hi : i ∈ s) : length (q.rows U i) ≤ price i := by
  obtain ⟨f,h,c⟩ := b U i hi
  simp only [h,OrderedBound.gluino,if_pos hi]
  rw [mul_comm (a^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left c (Real.sqrt_nonneg _)

include e in
theorem equation_bound (i : Fin q.degree) (hi : i ∉ s) :
    ∃ f : Slot n → ℂ, q.rows U i = equationRow a masslessTuning U f ∧
      a * Real.sqrt a * length f ≤ price i := by
  simp only [if_neg hi,one_mul]
  exact e U i hi

include r ha₁ b e

theorem physical : (∫ A, ‖W A‖ ∂law) ≤ part * ∏ i, B i := by
  have t := absolute β lo even a ha ha₁ a ha hβ q r price s
    (fun A => gluino_bound β A lo even a ha hβ q B s b)
    (fun A => equation_bound β A lo even a ha hβ q B s e)
  rwa [product_price β lo even a ha hβ q B s] at t

theorem physical_source :
    ‖actualU1SourceFunctional _ q‖ ≤ (part / base) * ∏ i, B i := by
  have t := source β lo even a ha ha₁ a ha hβ q r price s
    (fun A => gluino_bound β A lo even a ha hβ q B s b)
    (fun A => equation_bound β A lo even a ha hβ q B s e)
  rwa [product_price β lo even a ha hβ q B s,← div_mul_eq_mul_div] at t

end

/-! The physical massless crossing estimate with the same finite set of partition coefficients. -/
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
local notation "part" => series (n:=n) β ((s.card+3)/2) a
local notation "price" => fun i => (ite (i ∈ s) (Real.sqrt a) 1) * B i

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ


include r ha₁ b e L hE forced in
theorem physical_crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / base ≤
      Real.exp (-t) * (part / base) * ∏ i, B i := by
  have z := crossing β lo even a ha ha₁ a ha hβ q r price s
    (fun A => gluino_bound β A lo even a ha hβ q B s b)
    (fun A => equation_bound β A lo even a ha hβ q B s e) L E hE forced
  rwa [product_price β lo even a ha hβ q B s,← mul_assoc,
    ← div_mul_eq_mul_div,mul_div_assoc] at z

end

end
end XuGap.BalancedMass
#print axioms XuGap.BalancedMass.absolute
#print axioms XuGap.BalancedMass.source
#print axioms XuGap.BalancedMass.crossing
#print axioms XuGap.BalancedMass.product_price
#print axioms XuGap.BalancedMass.gluino_bound
#print axioms XuGap.BalancedMass.equation_bound
#print axioms XuGap.BalancedMass.physical
#print axioms XuGap.BalancedMass.physical_source
#print axioms XuGap.BalancedMass.physical_crossing
