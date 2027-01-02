import SpectralWindows.Original

/-! The normalized total variation over arbitrary Borel spectral assignments and the finite path forcing bound use the same row costs. -/
namespace XuGap.SpectralWindows
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ)
    (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ z : ℝ, 0 < z → ∀ i,
      length (F A i ᵥ* ModeProduct.changeBasis (overlap A) z) ≤ B i)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "R" => ∏ i, B i
local notation "G" => fun A : Config n => ModeProduct.density β A 0
local notation "W" => fun A : Config n => (gaugeDensity β A : ℂ) * fieldWord A masslessTuning k (F A)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (κ : ℝ → ι)
    (hκ : ∀ c, MeasurableSet {x | κ x = c})
local notation "V" => fun A : Config n => CellMeasure.variation β A κ F
local notation "K" => PairedCells.count k * ∏ i, B i
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include even p in
theorem point : V U ≤ G U * K := by
  have y := CellMeasure.optimized β U κ F even ∅ B
    (fun A g r hr i => by simpa using p A g r hr i)
  simpa only [Finset.card_empty] using y

include lo even p b hκ

theorem total :
    (∫ A, V A ∂law) / base ≤ K := by
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_comm,← ModeProduct.partition β lo even,
    ← integral_mul_const]
  exact CellMeasure.absolute β κ hκ F b _ ((ModeProduct.integrable β 0).mul_const _)
    (fun A => point β A even F B p κ)

theorem event (E : Set (Config n)) :
    (∫ A in E, V A ∂law) / base ≤ ((∫ A in E, G A ∂law) / base) * K := by
  rw [div_mul_eq_mul_div,← integral_mul_const]
  exact div_le_div_of_nonneg_right (CellMeasure.restricted β κ hκ F b _
    ((ModeProduct.integrable β 0).mul_const _) (fun A => point β A even F B p κ) E)
      (BareBound.zero_mass β lo even).le

include L hE forced in
theorem path :
    (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) / base ≤ Real.exp (-t) * K := by
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_assoc,mul_comm _ base,
    ← ModeProduct.partition β lo even,← integral_mul_const]
  exact CellMeasure.crossing β κ hκ F b _ ((ModeProduct.integrable β 0).mul_const _)
    (fun A => point β A even F B p κ) L E hE forced

end

/-! A massless finite U1 request at independent physical windows. Neither the volume nor the number of cells occurs in the normalized bounds. -/
section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ) (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ i, a^2 * length (F A i) ≤ B i)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "W" => rows a s t F
local notation "R" => ∏ i, price s t B i
variable {ι : Type} [DecidableEq ι] [Fintype ι] (κ : ℝ → ι)
    (hκ : ∀ c, MeasurableSet {x | κ x = c})
local notation "V" => fun A : Config n => CellMeasure.variation β A κ (rows a s t F)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {z : ℝ} (forced : ∀ x ∈ E, z ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include lo even ha ht b p

theorem physical (hβ : 0 ≤ β) :
    ‖actualU1SourceFunctional ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩ ⟨k,W⟩‖ ≤ R :=
  request β lo even W (measurable a s t F b) (price s t B)
    (fun A => bound β A a ha s t ht F B p) a ha hβ

include hκ

theorem variation : (∫ A, V A ∂law) / base ≤ PairedCells.count k * R :=
  total β lo even W (measurable a s t F b) (price s t B)
    (fun A => bound β A a ha s t ht F B p) κ hκ

include L hE forced in
theorem forcing : (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) / base ≤
    Real.exp (-z) * (PairedCells.count k * R) :=
  path β lo even W (measurable a s t F b) (price s t B)
    (fun A => bound β A a ha s t ht F B p) κ hκ L E hE forced

end

end
end XuGap.SpectralWindows
#print axioms XuGap.SpectralWindows.point
#print axioms XuGap.SpectralWindows.total
#print axioms XuGap.SpectralWindows.event
#print axioms XuGap.SpectralWindows.path
#print axioms XuGap.SpectralWindows.physical
#print axioms XuGap.SpectralWindows.variation
#print axioms XuGap.SpectralWindows.forcing
