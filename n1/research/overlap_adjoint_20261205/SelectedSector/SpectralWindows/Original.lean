import SpectralWindows.Rows

/-! Project at each prescribed physical threshold, with equality assigned to the low equation window. Different positions may have different thresholds. -/
namespace XuGap.SpectralWindows
noncomputable section
open scoped BigOperators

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

def splitAt (u x : ℝ) := decide (Real.sqrt x ≤ u)

theorem borel (u : ℝ) (c : Bool) : MeasurableSet {x | splitAt u x = c} := by
  have a : MeasurableSet {x | Real.sqrt x ≤ u} :=
    measurableSet_le Real.continuous_sqrt.measurable measurable_const
  cases c
  · simpa [splitAt,Set.compl_setOf] using a.compl
  simpa [splitAt] using a

def rows (A : Config n) (i : Fin k) :=
  if i ∈ s then smearedGluinoRow a (F A i) ᵥ* PairedCells.cell A (splitAt (a*t i)) false
  else equationRow a masslessTuning A (F A i) ᵥ* PairedCells.cell A (splitAt (a*t i)) true

def price (i : Fin k) := (if i ∈ s then (Real.sqrt (t i))⁻¹ else Real.sqrt (t i)) * B i

include b in
theorem measurable (i : Fin k) (j : Slot n) :
    Measurable (fun A => rows a s t F A i j) := by
  by_cases h : i ∈ s
  · simp only [rows,if_pos h]
    exact CellMeasure.row _ (borel _) (fun A l => smearedGluinoRow a (F A l))
      (fun l z => measurable_const.mul (b l z)) i false j
  simp only [rows,if_neg h]
  have y (l : Fin k) (z : Slot n) :
      Measurable (fun A => equationRow a masslessTuning A (F A l) z) := by
    refine measurable_const.mul (Finset.measurable_fun_sum _ (fun m _ => (b l m).mul ?_))
    letI : MeasurableSpace (Op n) := _root_.borel _
    letI : BorelSpace (Op n) := ⟨rfl⟩
    have v : Continuous (fun M : Op n => M m z) :=
      continuous_apply_apply (ρ:=fun _ _ : Slot n => ℂ) m z
    exact v.measurable.comp (WeightedTree.massive_measurable masslessTuning)
  exact CellMeasure.row _ (borel _) (fun A l => equationRow a masslessTuning A (F A l))
    y i true j

include ha ht p in
theorem bound (g : gaugeDensity β U ≠ 0) (r : ℝ) (hr : 0 < r) (i : Fin k) :
    length (rows a s t F U i ᵥ* ModeProduct.changeBasis (overlap U) r) ≤ price s t B i := by
  by_cases h : i ∈ s
  · rw [rows,price,if_pos h,if_pos h]
    refine (gluino U _ false r hr a (t i) ha (ht i) _ ?_).trans
      (mul_le_mul_of_nonneg_left (p U g i) (by positivity))
    intro x _ e
    simp [splitAt] at e
    exact e.le
  rw [rows,price,if_neg h,if_neg h]
  refine (equation U _ true r hr a (t i) ha (ht i) _ ?_).trans
    (mul_le_mul_of_nonneg_left (p U g i) (by positivity))
  intro x _ e
  simpa [splitAt] using e

end

/-! When the transformed costs are independent of the comparison scale, the exact vacuum pays the entire bound, including fields where it is zero. The unprojected sum over assignments loses no pairing factor. -/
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

include p in
theorem original : ‖W U‖ ≤ G U * R := by
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (gauge_density_nonnegative β U),ModeProduct.density,mul_assoc]
  by_cases g : gaugeDensity β U = 0
  · simp [g]
  refine mul_le_mul_of_nonneg_left ?_ (gauge_density_nonnegative β U)
  apply ModeProduct.optimize _ _
    (Finset.prod_nonneg (fun i _ => (OrderedBound.positive _).trans (p U g 1 zero_lt_one i)))
  intro z hz
  rw [pow_zero,div_one]
  exact (ModeProduct.word β U g z hz (F U)).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _)
      (fun i _ => p U g z hz i)) (ModeProduct.product_nonneg _ _))

include b p in
theorem integrable : Integrable W law := by
  have h : Measurable W := (Complex.measurable_ofReal.comp
    (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable).mul
    (WeightedTree.word_measurable masslessTuning b)
  exact ((ModeProduct.integrable β 0).mul_const R).mono' h.aestronglyMeasurable
    (Eventually.of_forall (fun A => original β A F B p))

include lo even b p

theorem absolute : (∫ A, ‖W A‖ ∂law) ≤ base * R := by
  rw [← ModeProduct.partition β lo even,← integral_mul_const]
  exact integral_mono (integrable β F b B p).norm
    ((ModeProduct.integrable β 0).mul_const _) (fun A => original β A F B p)

theorem request (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) :
    ‖actualU1SourceFunctional ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩ ⟨k,F⟩‖ ≤ R := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ A, W A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le,
    div_le_iff₀ hn,mul_comm]
  exact (norm_integral_le_integral_norm _).trans (absolute β lo even F b B p)

end

end
end XuGap.SpectralWindows
#print axioms XuGap.SpectralWindows.splitAt
#print axioms XuGap.SpectralWindows.borel
#print axioms XuGap.SpectralWindows.rows
#print axioms XuGap.SpectralWindows.price
#print axioms XuGap.SpectralWindows.measurable
#print axioms XuGap.SpectralWindows.bound
#print axioms XuGap.SpectralWindows.original
#print axioms XuGap.SpectralWindows.integrable
#print axioms XuGap.SpectralWindows.absolute
#print axioms XuGap.SpectralWindows.request
