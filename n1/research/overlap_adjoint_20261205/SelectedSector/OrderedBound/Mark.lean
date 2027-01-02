import OrderedBound.Bound

/-! The exactly ordered Majorana matrix is contractive on every configuration at mass with absolute value at most one. Reindexing preserves all row lengths. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (U : Config n) (m : ℝ) (hm : |m| ≤ 1)
    (F : Fin k → Slot n → ℂ)

omit [NeZero n] in
theorem relabel (v : Slot n → ℂ) :
    length (fun i => v ((slotOrder n).symm i)) = length v := by
  unfold length
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt ((slotOrder n).symm.sum_comp (fun i => ‖v i‖ ^ 2))

include hm in
theorem physical :
    ‖fieldWord U m k F‖ ≤ ∏ j, length (F j) := by
  have a := BareBound.majorana m U
  rw [max_eq_left hm] at a
  have c := compress _ _ (slotOrder n).symm.injective a
  exact (bound _ _ c).trans_eq (Finset.prod_congr rfl (fun i _ => relabel (F i)))

theorem massless :
    ‖fieldWord U masslessTuning k F‖ ≤ ∏ j, length (F j) :=
  physical U masslessTuning (by norm_num [masslessTuning]) F

include hm in
theorem empty : ‖vacuum U m‖ ≤ 1 := by
  rw [← fieldWord_empty]
  simpa using physical U m hm (k:=0) (fun i => Fin.elim0 i)

end

/-! The two microscopic rows retain their actual powers of spacing. Use the matrix action on the entire source vector. -/
section
open ActualFiniteSU2OverlapU01 Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (U : Config n) (a m : ℝ) (ha : 0 ≤ a) (hm : |m| ≤ 1)
    (f : Slot n → ℂ)

omit [NeZero n] in
theorem scalar {ι : Type} [Fintype ι] (v : ι → ℂ) (c : ℂ) :
    length (fun i => c * v i) = ‖c‖ * length v := by
  change ‖(EuclideanSpace.equiv ι ℂ).symm (c • v)‖ = _
  rw [map_smul,norm_smul]
  rfl

omit [NeZero n] in
theorem gluino :
    length (smearedGluinoRow (n:=n) a f) = a^2 * Real.sqrt a * length f := by
  unfold smearedGluinoRow
  rw [scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

include ha hm in
theorem equation :
    length (equationRow a m U f) ≤ a * Real.sqrt a * length f := by
  have e : equationRow a m U f =
      fun i => ((a * Real.sqrt a : ℝ):ℂ) * (f ᵥ* massive U m) i := rfl
  rw [e,scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have h := BareBound.dirac m U
  rw [max_eq_left hm] at h
  exact mul_le_mul_of_nonneg_left
    ((right _ _).trans (mul_le_of_le_one_left (positive f) h)) (by positivity)

end

/-! Integrate the original numerator on the massless regulator using a length bound per ordered row. The gauge integral and the actual partition remain distinct. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory
variable {n : ℕ} [NeZero n] (g : 2 ≤ n) (e : Even n)
    (a : ℝ) (ha : 0 < a) (β : ℝ) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,g,e⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
local notation "W" => BlockNoise.word g e a ha β hβ q
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (B : Fin q.degree → ℝ) (b : ∀ U j, length (q.rows U j) ≤ B j)

include b in
theorem point (U : Config n) :
    ‖W U‖ ≤ ‖gaugeDensity β U‖ * ∏ j, B j := by
  rw [BlockNoise.word,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((massless U (q.rows U)).trans
    (Finset.prod_le_prod (fun _ _ => positive _) (fun j _ => b U j))) (norm_nonneg _)

include r b in
theorem absolute :
    (∫ U, ‖W U‖ ∂linkMeasure n) ≤
      (∫ U, ‖gaugeDensity β U‖ ∂linkMeasure n) * ∏ j, B j := by
  rw [← integral_mul_const]
  exact integral_mono (BlockNoise.request_integrable g e a ha β hβ q r).norm
    ((BareBound.gauge_integrable β).mul_const _) (point g e a ha β hβ q B b)

include r b in
theorem normalized :
    ‖actualU1SourceFunctional _ q‖ ≤
      (∫ U, ‖gaugeDensity β U‖ ∂linkMeasure n) * (∏ j, B j) / Z := by
  have hn := BareBound.zero_mass β g e
  change ‖(∫ U, W U ∂linkMeasure n) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right
    ((norm_integral_le_integral_norm _).trans (absolute g e a ha β hβ q r B b)) hn.le

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.relabel
#print axioms XuGap.OrderedBound.physical
#print axioms XuGap.OrderedBound.massless
#print axioms XuGap.OrderedBound.empty
#print axioms XuGap.OrderedBound.scalar
#print axioms XuGap.OrderedBound.gluino
#print axioms XuGap.OrderedBound.equation
#print axioms XuGap.OrderedBound.point
#print axioms XuGap.OrderedBound.absolute
#print axioms XuGap.OrderedBound.normalized
