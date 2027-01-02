import RelativeWord.Equation

/-! Restore the gauge density pointwise. At a zero of that density the undivided massless source and all comparison densities vanish. -/
namespace XuGap.RelativeWord
noncomputable section
open scoped BigOperators

section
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

theorem weighted (U : Config n) (b : gaugeDensity β U ≠ 0 →
    ‖fieldWord U masslessTuning q.degree (q.rows U)‖ ≤ (vacuum U m).re * ∏ j, B j) :
    ‖W U‖ ≤ V m U * ∏ j, B j := by
  rw [BlockNoise.word,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (gauge_density_nonnegative β U),BlockNoise.vacuum,WeightedTree.partition,
    Complex.re_ofReal_mul,mul_assoc]
  rcases eq_or_ne (gaugeDensity β U) 0 with e|e
  · simp [e]
  exact mul_le_mul_of_nonneg_left (b e) (gauge_density_nonnegative β U)

include r in
theorem absolute (b : ∀ U, ‖W U‖ ≤ V m U * ∏ j, B j) :
    (∫ U, ‖W U‖ ∂linkMeasure n) ≤ Z m * ∏ j, B j := by
  have h := integral_mono (BlockNoise.request_integrable lo even a ha β hβ q r).norm
    ((BlockNoise.vacuum_int β m).mul_const _) b
  rw [integral_mul_const,BlockNoise.vacuum_total] at h
  exact h

include r in
theorem normalized (b : ∀ U, ‖W U‖ ≤ V m U * ∏ j, B j) :
    ‖actualU1SourceFunctional _ q‖ ≤ Z m * (∏ j, B j) / Z masslessTuning := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ U, W U ∂linkMeasure n) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute lo even a ha β hβ q r m B b)) hn.le

end

/-! The original finite source functional on equation rows has a product bound with no ratio of partition functions. The estimate also controls the integral of the absolute numerator. -/
section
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
variable {k : ℕ} (F : Fin k → Slot n → ℂ)

def request : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩ :=
  ⟨k,fun U i => equationRow a masslessTuning U (F i)⟩

local notation "req" => request lo even a ha β hβ F
local notation "costs" => fun j => a * Real.sqrt a * length (F j)
local notation "source" => BlockNoise.word lo even a ha β hβ req

theorem rows (i : Fin k) : BareBound.BoundedRow (fun U => (req).rows U i) :=
  BareBound.equation a masslessTuning (F i)

theorem domination (U : Config n) :
    ‖source U‖ ≤ V masslessTuning U * ∏ j, costs j :=
  weighted lo even a ha β hβ req masslessTuning costs U
    (fun g => equation β U g F lo even a ha.le)

theorem integral :
    (∫ U, ‖source U‖ ∂linkMeasure n) ≤ Z masslessTuning * ∏ j, costs j :=
  absolute lo even a ha β hβ req (rows lo even a ha β hβ F) masslessTuning costs
    (domination lo even a ha β hβ F)

theorem observable :
    ‖actualU1SourceFunctional _ req‖ ≤ ∏ j, costs j := by
  have h := normalized lo even a ha β hβ req (rows lo even a ha β hβ F)
    masslessTuning costs (domination lo even a ha β hβ F)
  rw [mul_div_cancel_left₀ _ (BareBound.zero_mass β lo even).ne'] at h
  exact h

end

/-! Only the unrestricted slots in the original ordering carry the inverse square root loss. Field-dependent equation rows may be interleaved at any positions. -/
section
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
variable (s : Finset (Fin q.degree))
    (b : ∀ U j, j ∈ s → length (q.rows U j) ≤ B j)
    (e : ∀ U j, j ∉ s → ∃ f : Slot n → ℂ,
      q.rows U j = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B j)
local notation "prices" => fun j => (ite (j ∈ s) (Real.sqrt m)⁻¹ 1) * B j

omit [NeZero n] in
theorem prices_prod :
    (∏ j, prices j) = ((Real.sqrt m)⁻¹)^s.card * ∏ j, B j := by
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  simp

include b e hm u in
theorem mixed_point (U : Config n) :
    ‖W U‖ ≤ V m U * (∏ j, prices j) := by
  refine weighted lo even a ha β hβ q m prices U (fun g =>
    majorized β U g m (q.rows U) lo even prices (fun j => ?_) hm u)
  by_cases d : j ∈ s
  · rw [if_pos d]
    exact (raw β U g m hm u _).trans (mul_le_mul_of_nonneg_left (b U j d) (by positivity))
  obtain ⟨f,v,c⟩ := e U j d
  rw [if_neg d,one_mul,v]
  exact (equation_cost β U g m hm u a ha.le f).trans c

include r b e hm u in
theorem mixed :
    ‖actualU1SourceFunctional _ q‖ ≤
      Z m * (((Real.sqrt m)⁻¹)^s.card * ∏ j, B j) / Z masslessTuning := by
  rw [← prices_prod lo even a ha β hβ q m B s]
  exact normalized lo even a ha β hβ q r m prices
    (mixed_point lo even a ha β hβ q m hm u B s b e)

end

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.weighted
#print axioms XuGap.RelativeWord.absolute
#print axioms XuGap.RelativeWord.normalized
#print axioms XuGap.RelativeWord.request
#print axioms XuGap.RelativeWord.rows
#print axioms XuGap.RelativeWord.domination
#print axioms XuGap.RelativeWord.integral
#print axioms XuGap.RelativeWord.observable
#print axioms XuGap.RelativeWord.prices_prod
#print axioms XuGap.RelativeWord.mixed_point
#print axioms XuGap.RelativeWord.mixed
