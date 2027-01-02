import MassPair.Mixed

/-! The original normalized source is bounded by its row factors and an explicit fourth-order trace remainder. No massive partition quotient occurs. -/
namespace XuGap.MassPair
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v
local notation "err" => fun A : Config n => density β A m v * remainder A m
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U j, j ∈ s → length (q.rows U j) ≤ B j)
    (e : ∀ U j, j ∉ s → ∃ f : Slot n → ℂ,
      q.rows U j = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B j)
local notation "costs" => fun j => (ite (j ∈ s) (Real.sqrt (Real.sqrt 2 / m)) 1) * B j
local notation "bound" => (Real.sqrt (Real.sqrt 2 / m))^s.card * ∏ j, B j
local notation "pay" => Z masslessTuning + ∫ A, err A ∂law

include b e r hm u hv h twice

theorem absolute :
    (∫ U, ‖W U‖ ∂law) ≤ pay * bound := by
  have i := BlockNoise.request_integrable lo even a ha β hβ q r
  have j := density_int β m hm u v hv h twice lo even
  have d := integral_mono i.norm (j.mul_const _)
    (fun U => point β U m hm u v hv h twice lo even a ha hβ q B s b e)
  rw [integral_mul_const] at d
  exact d.trans (mul_le_mul_of_nonneg_right
    (comparison_bound β m hm u v hv h twice lo even)
    (price_pos β m lo even a ha hβ q B s b e))

theorem normalized :
    ‖actualU1SourceFunctional _ q‖ ≤ pay * bound / Z masslessTuning := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ U, W U ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute β m hm u v hv h twice lo even a ha hβ q r B s b e)) hn.le

end

/-! On the complete paths the positive error and the original vacuum share the same transition and exponential crossing bound. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v
local notation "err" => fun A : Config n => density β A m v * remainder A m
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U j, j ∈ s → length (q.rows U j) ≤ B j)
    (e : ∀ U j, j ∉ s → ∃ f : Slot n → ℂ,
      q.rows U j = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B j)
local notation "costs" => fun j => (ite (j ∈ s) (Real.sqrt (Real.sqrt 2 / m)) 1) * B j
local notation "bound" => (Real.sqrt (Real.sqrt 2 / m))^s.card * ∏ j, B j
local notation "pay" => Z masslessTuning + ∫ A, err A ∂law
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include hm u hv h twice lo even L hE forced in
theorem error_crossing :
    (∫ x in E, ρ x.1 x.2 * err x.1 ∂joint) ≤
      Real.exp (-t) * ∫ A, err A ∂law := by
  haveI := BlockNoise.finite n
  exact PathMaximum.weighted L E hE forced (error_int β m hm u v hv h twice lo even)
    (fun A => (dominated β A m hm u v hv h twice lo even).1)

include b e r hm u hv h twice L hE forced in
theorem crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / Z masslessTuning ≤
      Real.exp (-t) * (pay * bound) / Z masslessTuning := by
  haveI := BlockNoise.finite n
  have z := BareBound.zero_mass β lo even
  have i := (BlockNoise.request_integrable lo even a ha β hβ q r).norm
  refine div_le_div_of_nonneg_right (le_trans ?_
    (mul_le_mul_of_nonneg_left (absolute β m hm u v hv h twice lo even a ha hβ q r B s b e)
      (Real.exp_pos (-t)).le)) z.le
  refine le_trans (le_of_eq ?_) (PathMaximum.weighted L E hE forced i
    (fun _ => norm_nonneg _))
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)]))

include b e r hm u hv h twice L hE forced in
theorem restricted :
    ‖(∫ x in E, ρ x.1 x.2 • W x.1 ∂joint) /
      denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (-t) * (pay * bound) / Z masslessTuning := by
  have z := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg z.le]
  exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) z.le).trans
    (crossing β m hm u v hv h twice lo even a ha hβ q r B s b e L E hE forced)

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.absolute
#print axioms XuGap.MassPair.normalized
#print axioms XuGap.MassPair.error_crossing
#print axioms XuGap.MassPair.crossing
#print axioms XuGap.MassPair.restricted
