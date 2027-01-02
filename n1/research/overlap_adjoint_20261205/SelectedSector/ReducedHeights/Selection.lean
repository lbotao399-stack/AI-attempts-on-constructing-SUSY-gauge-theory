import ReducedHeights.Physical

/-! Test the two products directly, replacing only zero coordinates in the denominator. This region is Borel even at the discontinuity at zero. -/
namespace XuGap.ReducedHeights
noncomputable section
open scoped BigOperators

section
open KernelOrder (zeros)
open HeightBalance (above below price)
variable {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (x : Fin k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (r : ℝ) (hr : 0 < r)
    (occupied : Finset.univ.filter (fun i => x i = 0) ⊆ s)

open MeasureTheory

def region : Set (Fin k → ℝ) :=
  {y | (∏ i, above a s y i) ≤ M * ∏ i, reduced a s y i}

def gate (y : Fin k → ℝ) : ℂ :=
  Set.indicator (region a s M) (fun _ => (1:ℂ)) y

theorem borel : MeasurableSet (region a s M) := by
  have u (i : Fin k) : Continuous (fun y : Fin k → ℝ => above a s y i) := by
    by_cases h : i ∈ s <;> simp only [above,h,↓reduceIte] <;> fun_prop
  have v (i : Fin k) : Continuous (fun y : Fin k → ℝ => below a s y 0 i) := by
    by_cases h : i ∈ s <;> simp only [below,h,↓reduceIte] <;> fun_prop
  have e (i : Fin k) : Measurable (fun y : Fin k → ℝ => reduced a s y i) :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const (v i).measurable
  exact measurableSet_le (continuous_finsetProd _ (fun i _ => u i)).measurable
    (measurable_const.mul (Finset.measurable_fun_prod _ (fun i _ => e i)))

theorem measurable : Measurable (gate a s M) :=
  measurable_const.indicator (borel a s M)

include hM in
theorem budget : allowed a s x M (gate a s M x) := by
  by_cases h : x ∈ region a s M
  · rw [allowed,gate,Set.indicator_of_mem h,norm_one,one_mul]
    exact h
  rw [allowed,gate,Set.indicator_of_notMem h,norm_zero,zero_mul]
  refine mul_nonneg hM (Finset.prod_nonneg (fun i _ => ?_))
  rw [reduced,below]
  split_ifs <;> positivity

theorem either : gate a s M x = 1 ∨ gate a s M x = 0 := by
  by_cases h : x ∈ region a s M
  · exact Or.inl (Set.indicator_of_mem h _)
  exact Or.inr (Set.indicator_of_notMem h _)

end

/-! Split both the signed physical word and the exact absolute variation. The selected part costs the stratum sum. -/
section
open HeightBalance (rows borel)
open KernelOrder (nullity)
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
      allowed a s x M (w A x))
local notation "Q" => fun A => rows A a s (F A)
local notation "C" => M * (PairedCells.count k * ∏ i, B i)
local notation "V" => fun A : Config n => HeightLabels.mass A β Q w
local notation "J" => fun A : Config n => HeightLabels.joint A β Q w
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => fun A : Config n => density β A (s.card/2) a
local notation "I" => series (n:=n) β (s.card/2) a
local notation "small" => fun _ : Config n => gate a s M
local notation "large" => fun (_ : Config n) x => 1 - gate a s M x
local notation "selected" => fun A : Config n => HeightLabels.mass A β Q small

theorem partition :
    selected U + HeightLabels.mass U β Q large = SharpVariation.sharp U β Q := by
  rw [← HeightLabels.unit_mass]
  dsimp only
  simp only [HeightLabels.mass_sum U _ (HeightLabels.resolutionAt U),
    ← mul_add,← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rcases either a s (HeightLabels.height U (SharpVariation.mesh (HeightLabels.resolutionStage U)) ∘ f) M with h|h <;> simp [h]

theorem exact :
    HeightLabels.joint U β Q small + HeightLabels.joint U β Q large =
      (gaugeDensity β U : ℂ) * fieldWord U masslessTuning k (Q U) := by
  rw [← HeightLabels.unit U β Q]
  simp only [HeightLabels.joint_sum U _ (HeightLabels.resolutionAt U),
    ← mul_add,← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ => ?_)
  ring

include lo even ha b p hM in
theorem selected_absolute : (∫ A, selected A ∂law) / base ≤ (I / base) * C :=
  absolute β lo even a ha s F b B p M hM small
    ((measurable a s M).comp measurable_snd)
    (fun _ _ x _ => budget a s x M hM)

end

end
end XuGap.ReducedHeights
#print axioms XuGap.ReducedHeights.region
#print axioms XuGap.ReducedHeights.gate
#print axioms XuGap.ReducedHeights.borel
#print axioms XuGap.ReducedHeights.measurable
#print axioms XuGap.ReducedHeights.budget
#print axioms XuGap.ReducedHeights.either
#print axioms XuGap.ReducedHeights.partition
#print axioms XuGap.ReducedHeights.exact
#print axioms XuGap.ReducedHeights.selected_absolute
