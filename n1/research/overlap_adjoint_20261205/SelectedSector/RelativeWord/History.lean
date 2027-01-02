import RelativeWord.Mixed

/-! Full-history variation domination and a single exponential bound on any forcing event. No division by a pointwise vacuum density. -/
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

include L r in
theorem variation (b : ∀ U, ‖W U‖ ≤ V m U * ∏ j, B j) :
    (∫ w in E, ‖p w.1 w.2 • W w.1‖ ∂joint) ≤
      (∫ w in E, p w.1 w.2 * V m w.1 ∂joint) * ∏ j, B j := by
  have i := PathMaximum.integrable_path L
    (BlockNoise.request_integrable lo even a ha β hβ q r)
  have v : Integrable (fun w => p w.1 w.2 * V m w.1) joint :=
    PathMaximum.integrable_path L (BlockNoise.vacuum_int β m)
  rw [← integral_mul_const]
  refine integral_mono i.norm.restrict (v.restrict.mul_const _) fun w => ?_
  rw [norm_smul,Real.norm_of_nonneg (L.positive _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (b _) (L.positive _ _)

include L r hE forced in
theorem crossing (b : ∀ U, ‖W U‖ ≤ V m U * ∏ j, B j) :
    (∫ w in E, ‖p w.1 w.2 • W w.1‖ ∂joint) / Z masslessTuning ≤
      Real.exp (-t) * (Z m * ∏ j, B j) / Z masslessTuning := by
  haveI := BlockNoise.finite n
  have z := BareBound.zero_mass β lo even
  have i := (BlockNoise.request_integrable lo even a ha β hβ q r).norm
  refine div_le_div_of_nonneg_right (le_trans ?_
    (mul_le_mul_of_nonneg_left (absolute lo even a ha β hβ q r m B b)
      (Real.exp_pos (-t)).le)) z.le
  refine le_trans (le_of_eq ?_) (PathMaximum.weighted L E hE forced i
    (fun _ => norm_nonneg _))
  exact integral_congr_ae (Filter.Eventually.of_forall (fun w => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)]))

include L r hE forced in
theorem restricted (b : ∀ U, ‖W U‖ ≤ V m U * ∏ j, B j) :
    ‖(∫ w in E, p w.1 w.2 • W w.1 ∂joint) /
      denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (-t) * (Z m * ∏ j, B j) / Z masslessTuning := by
  have z := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg z.le]
  exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) z.le).trans
    (crossing lo even a ha β hβ q r m B L E hE forced b)

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.variation
#print axioms XuGap.RelativeWord.crossing
#print axioms XuGap.RelativeWord.restricted
