import HeightBalance.Absolute

/-! Exact gauge-density domination on the original massless law, with no condition on the residual singular gap. All joint multipliers in the stated budget are allowed. -/
namespace XuGap.HeightBalance
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ) (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ i, a^2 * length (F A i) ≤ B i)
    (M : ℝ) (hM : 0 ≤ M)
    (w : Config n → (Fin k → ℝ) → ℂ)
    (z : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
    (u : ∀ A, gaugeDensity β A ≠ 0 → ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      balanced a s x M (w A x))
local notation "Q" => fun A => rows A a s (F A)
local notation "C" => M * (PairedCells.count k * ∏ i, B i)
local notation "V" => fun A : Config n => HeightLabels.mass A β Q w
local notation "J" => fun A : Config n => HeightLabels.joint A β Q w
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => fun A : Config n => ModeProduct.density β A 0

include b in
theorem borel (i : Fin k) (j : Slot n) :
    Measurable (fun A => Q A i j) := by
  by_cases h : i ∈ s
  · simp only [rows,if_pos h]
    exact measurable_const.mul (b i j)
  simp only [rows,if_neg h]
  refine measurable_const.mul (Finset.measurable_fun_sum _ (fun m _ => (b i m).mul ?_))
  letI : MeasurableSpace (Op n) := _root_.borel _
  letI : BorelSpace (Op n) := ⟨rfl⟩
  have v : Continuous (fun W : Op n => W m j) :=
    continuous_apply_apply (ρ:=fun _ _ : Slot n => ℂ) m j
  exact v.measurable.comp (WeightedTree.massive_measurable masslessTuning)

include even ha p hM u

theorem gauge : V U ≤ G U * C := by
  dsimp only
  rw [HeightLabels.mass_sum U _ (HeightLabels.resolutionAt U),
    ModeProduct.density,mul_assoc]
  by_cases g : gaugeDensity β U = 0
  · simp [g]
  exact mul_le_mul_of_nonneg_left (sum β U g even _ (HeightLabels.resolutionAt U)
    a ha s (F U) M hM B (p U g) (w U) (u U g)) (gauge_density_nonnegative β U)

include b z

theorem integrable : Integrable V law :=
  HeightLabels.integrable β Q (borel a s F b) w z _
    ((ModeProduct.integrable β 0).mul_const _) (fun A => gauge β A even a ha s F B p M hM w u)

theorem tested (E : Set (Config n)) :
    ‖∫ A in E, J A ∂law‖ ≤ ∫ A in E, V A ∂law :=
  HeightLabels.test β Q (borel a s F b) w z _
    ((ModeProduct.integrable β 0).mul_const _) (fun A => gauge β A even a ha s F B p M hM w u) E

end

/-! An absolute all-degree estimate at precisely zero sea mass. The spectral weighting leaves the physical denominator and the forcing-event law unchanged. -/
section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open scoped Matrix Matrix.Norms.L2Operator
open OrderedBound (length)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n)
    {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Config n → Fin k → Slot n → ℂ)
    (b : ∀ i j, Measurable (fun A => F A i j))
    (B : Fin k → ℝ) (p : ∀ A, gaugeDensity β A ≠ 0 → ∀ i, a^2 * length (F A i) ≤ B i)
    (M : ℝ) (hM : 0 ≤ M)
    (w : Config n → (Fin k → ℝ) → ℂ)
    (z : Measurable (fun y : Config n × (Fin k → ℝ) => w y.1 y.2))
    (u : ∀ A, gaugeDensity β A ≠ 0 → ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      balanced a s x M (w A x))
local notation "Q" => fun A => rows A a s (F A)
local notation "C" => M * (PairedCells.count k * ∏ i, B i)
local notation "V" => fun A : Config n => HeightLabels.mass A β Q w
local notation "J" => fun A : Config n => HeightLabels.joint A β Q w
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => fun A : Config n => ModeProduct.density β A 0
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include lo even ha b p hM z u

theorem event (S : Set (Config n)) :
    (∫ A in S, V A ∂law) / base ≤ ((∫ A in S, G A ∂law) / base) * C := by
  rw [div_mul_eq_mul_div,← integral_mul_const]
  exact div_le_div_of_nonneg_right (integral_mono
    (integrable β even a ha s F b B p M hM w z u).integrableOn
    ((ModeProduct.integrable β 0).mul_const _).integrableOn
    (fun A => gauge β A even a ha s F B p M hM w u))
      (BareBound.zero_mass β lo even).le

theorem absolute : (∫ A, V A ∂law) / base ≤ C := by
  have y := event β lo even a ha s F b B p M hM w z u Set.univ
  rwa [Measure.restrict_univ,ModeProduct.partition β lo even,
    div_self (BareBound.zero_mass β lo even).ne',one_mul] at y

theorem physical :
    ‖(∫ A, J A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ C := by
  have hn := BareBound.zero_mass β lo even
  have e := tested β even a ha s F b B p M hM w z u Set.univ
  rw [Measure.restrict_univ] at e
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact (div_le_div_of_nonneg_right e hn.le).trans
    (absolute β lo even a ha s F b B p M hM w z u)

include L hE forced in
theorem crossing :
    (∫ x in E, ρ x.1 x.2 * V x.1 ∂joint) / base ≤ Real.exp (-t) * C := by
  haveI := BlockNoise.finite n
  rw [div_le_iff₀ (BareBound.zero_mass β lo even),mul_assoc]
  exact (PathMaximum.weighted L E hE forced (integrable β even a ha s F b B p M hM w z u)
    (fun A => HeightLabels.nonnegative A β Q w)).trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (BareBound.zero_mass β lo even)).mp
        (absolute β lo even a ha s F b B p M hM w z u)) (Real.exp_pos _).le)

end

end
end XuGap.HeightBalance
#print axioms XuGap.HeightBalance.borel
#print axioms XuGap.HeightBalance.gauge
#print axioms XuGap.HeightBalance.integrable
#print axioms XuGap.HeightBalance.tested
#print axioms XuGap.HeightBalance.event
#print axioms XuGap.HeightBalance.absolute
#print axioms XuGap.HeightBalance.physical
#print axioms XuGap.HeightBalance.crossing
