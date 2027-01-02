import RelativeWord.History

/-! Every finite observed path uses the physical massless partition. All equation words pay just the original tests and the single crossing probability. -/
namespace XuGap.RelativeWord
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU2GaugeMass ActualU2PfaffianBinomial
open OrderedBound MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (lo : 2 ≤ n) (even : Even n)
    (a : ℝ) (ha : 0 < a) (β : ℝ) (hβ : 0 ≤ β)
variable (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {p d h : Config n → Y → ℝ} (L : PathMaximum.Law μ p d h)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ w ∈ E, t ≤ h w.1 w.2)
local notation "joint" => Measure.prod (linkMeasure n) μ
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
local notation "req" => request lo even a ha β hβ F
local notation "costs" => fun j => a * Real.sqrt a * length (F j)
local notation "source" => BlockNoise.word lo even a ha β hβ req
variable (s : Finset (Fin q.degree))
    (b : ∀ U j, j ∈ s → length (q.rows U j) ≤ B j)
    (e : ∀ U j, j ∉ s → ∃ f : Slot n → ℂ,
      q.rows U j = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B j)
local notation "prices" => fun j => (ite (j ∈ s) (Real.sqrt m)⁻¹ 1) * B j

include L in
theorem equation_event :
    (∫ w in E, ‖p w.1 w.2 • source w.1‖ ∂joint) ≤
      (∫ w in E, p w.1 w.2 * V masslessTuning w.1 ∂joint) * ∏ j, costs j :=
  variation lo even a ha β hβ req (rows lo even a ha β hβ F) masslessTuning costs L E
    (domination lo even a ha β hβ F)

include L hE forced in
theorem equation_crossing :
    (∫ w in E, ‖p w.1 w.2 • source w.1‖ ∂joint) / Z masslessTuning ≤
      Real.exp (-t) * ∏ j, costs j := by
  have d := crossing lo even a ha β hβ req (rows lo even a ha β hβ F) masslessTuning
    costs L E hE forced (domination lo even a ha β hβ F)
  rw [mul_left_comm, mul_div_cancel_left₀ _ (BareBound.zero_mass β lo even).ne'] at d
  exact d

include L hE forced in
theorem equation_word :
    ‖(∫ w in E, p w.1 w.2 • source w.1 ∂joint) /
      denominator (n:=n) β masslessTuning‖ ≤ Real.exp (-t) * ∏ j, costs j := by
  have z := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg z.le]
  exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) z.le).trans
    (equation_crossing lo even a ha β hβ L E hE forced F)

include r hm u b e L hE forced in
theorem mixed_crossing :
    (∫ w in E, ‖p w.1 w.2 • W w.1‖ ∂joint) / Z masslessTuning ≤
      Real.exp (-t) * (Z m * (((Real.sqrt m)⁻¹)^s.card * ∏ j, B j)) / Z masslessTuning := by
  rw [← prices_prod lo even a ha β hβ q m B s]
  exact crossing lo even a ha β hβ q r m prices L E hE forced
    (mixed_point lo even a ha β hβ q m hm u B s b e)

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.equation_event
#print axioms XuGap.RelativeWord.equation_crossing
#print axioms XuGap.RelativeWord.equation_word
#print axioms XuGap.RelativeWord.mixed_crossing
