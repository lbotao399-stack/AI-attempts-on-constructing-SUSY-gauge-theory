import HeightBalance.Physical

/-! Select directly by the product of the true singular heights. Keep equality, including the boundary with two zero products. No chosen pairing or ordering of the height tuple is required. -/
namespace XuGap.HeightBalance
noncomputable section
open scoped BigOperators

section
variable {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (x : Fin k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (r : ℝ) (hr : 0 < r)

open MeasureTheory

def allowed : Set (Fin k → ℝ) :=
  {y | (∏ i, above a s y i) ≤ M * ∏ i, below a s y 0 i}

def gate (y : Fin k → ℝ) : ℂ :=
  Set.indicator (allowed a s M) (fun _ => (1:ℂ)) y

theorem closed : IsClosed (allowed a s M) := by
  have u (i : Fin k) : Continuous (fun y : Fin k → ℝ => above a s y i) := by
    by_cases h : i ∈ s <;> simp only [above,h,↓reduceIte] <;> fun_prop
  have v (i : Fin k) : Continuous (fun y : Fin k → ℝ => below a s y 0 i) := by
    by_cases h : i ∈ s <;> simp only [below,h,↓reduceIte] <;> fun_prop
  exact isClosed_le (continuous_finsetProd _ (fun i _ => u i))
    (continuous_const.mul (continuous_finsetProd _ (fun i _ => v i)))

theorem measurable : Measurable (gate a s M) :=
  measurable_const.indicator (closed a s M).measurableSet

include hM in
theorem budget : balanced a s x M (gate a s M x) := by
  by_cases h : x ∈ allowed a s M
  · rw [balanced,gate,Set.indicator_of_mem h,norm_one,one_mul]
    exact h
  rw [balanced,gate,Set.indicator_of_notMem h,norm_zero,zero_mul]
  refine mul_nonneg hM (Finset.prod_nonneg (fun i _ => ?_))
  rw [below]
  split <;> positivity

theorem either : gate a s M x = 1 ∨ gate a s M x = 0 := by
  by_cases h : x ∈ allowed a s M
  · exact Or.inl (Set.indicator_of_mem h _)
  exact Or.inr (Set.indicator_of_notMem h _)

end

/-! Partition the full signed request and its sharp variation exactly. The selected region costs at most M times the row product and pairing count. -/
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
theorem region : (∫ A, selected A ∂law) / base ≤ C :=
  absolute β lo even a ha s F b B p M hM small
    ((measurable a s M).comp measurable_snd)
    (fun _ _ x _ => budget a s x M hM)

end

/-! Along arbitrary actual lattices with uniformly bounded test norms, the sharp absolute contribution from the region of vanishing product ratio tends to zero. -/
section
open Filter Topology MeasureTheory ActualFiniteSU2OverlapU01
open OrderedBound (length)
variable {k : ℕ} (s : Finset (Fin k))
    (B : Fin k → ℝ) (q : ActualU1FiniteStages)
    (F : ∀ l, (q l).gaugeConfig → Fin k → (q l).slots → ℂ)
    (b : ∀ l i z, Measurable (fun A => F l A i z))
    (p : ∀ l A, gaugeDensity (q l).beta A ≠ 0 → ∀ i,
      (q l).spacing^2 * length (F l A i) ≤ B i)
    (M : ℕ → ℝ) (hM : ∀ l, 0 ≤ M l) (t : Tendsto M atTop (𝓝 0))
local notation "W" => fun (l : ℕ) (A : FixedRegulator.gaugeConfig (q l)) =>
  rows A (FixedRegulator.spacing (q l)) s (F l A)
local notation "V" => fun (l : ℕ) (A : FixedRegulator.gaugeConfig (q l)) =>
  HeightLabels.mass A (FixedRegulator.beta (q l)) (W l)
    (fun _ => gate (FixedRegulator.spacing (q l)) s (M l))
local notation "law" => fun l => linkMeasure (Geometry.n (FixedRegulator.geometry (q l)))

include b p hM t

theorem limit : Tendsto (fun l => (∫ A, V l A ∂(law l)) / (actualU1VacuumDenominator (q l)).re)
    atTop (𝓝 0) := by
  have h := t.mul_const (PairedCells.count k * ∏ i, B i)
  rw [zero_mul] at h
  refine squeeze_zero (fun l => ?_) (fun l => ?_) h
  · exact div_nonneg (integral_nonneg (fun A => HeightLabels.nonnegative A _ _ _))
      (BareBound.zero_mass (q l).beta (q l).geometry.lower (q l).geometry.even).le
  exact region (q l).beta (q l).geometry.lower (q l).geometry.even _
    (q l).spacing_pos s _ (b l) B (p l) (M l) (hM l)

end

end
end XuGap.HeightBalance
#print axioms XuGap.HeightBalance.allowed
#print axioms XuGap.HeightBalance.gate
#print axioms XuGap.HeightBalance.closed
#print axioms XuGap.HeightBalance.measurable
#print axioms XuGap.HeightBalance.budget
#print axioms XuGap.HeightBalance.either
#print axioms XuGap.HeightBalance.partition
#print axioms XuGap.HeightBalance.exact
#print axioms XuGap.HeightBalance.region
#print axioms XuGap.HeightBalance.limit
