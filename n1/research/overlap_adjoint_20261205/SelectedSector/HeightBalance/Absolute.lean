import HeightBalance.Rows

/-! A test may depend on all height labels at once. Its budget compares two products, with no singular division on either side of the hypothesis. -/
namespace XuGap.HeightBalance
noncomputable section
open scoped BigOperators

section
variable {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (x : Fin k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (r : ℝ) (hr : 0 < r)

def above (i : Fin k) := if i ∈ s then Real.sqrt a else Real.sqrt (x i)
def below (i : Fin k) := if i ∈ s then max r (Real.sqrt (x i)) else Real.sqrt a
def price (i : Fin k) := above a s x i / below a s x r i

def balanced (w : ℂ) := ‖w‖ * ∏ i, above a s x i ≤ M * ∏ i, below a s x 0 i

theorem nonnegative (i : Fin k) : 0 ≤ price a s x r i := by
  rw [price,above,below]
  split <;> positivity

include ha hr in
theorem positive (i : Fin k) : 0 < below a s x r i := by
  rw [below]
  split <;> positivity

include ha hr hM in
theorem ratio (w : ℂ) (h : balanced a s x M w) :
    ‖w‖ * ∏ i, price a s x r i ≤ M := by
  unfold price
  rw [Finset.prod_div_distrib,← mul_div_assoc,div_le_iff₀
    (Finset.prod_pos (fun i _ => positive a ha s x r hr i))]
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod ?_ ?_) hM)
  · intro i _
    rw [below]
    split <;> positivity
  intro i _
  simp only [below]
  split
  · exact max_le_max hr.le (le_refl _)
  exact le_rfl

end

/-! The ordered massless component with its joint multiplier is bounded by the actual vacuum times projected physical test norms. The two height products are compared before removing the auxiliary floor. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)
open HeightLabels (height)
open PairedCells (cell)
variable (h : SharpVariation.separates U κ) (c : ι) (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r
local notation "P" => cell U κ c
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => height U κ c
local notation "m" => max r (Real.sqrt (height U κ c))
variable {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Fin k → Slot n → ℂ) (f : Fin k → ι)
    (M : ℝ) (hM : 0 ≤ M) (w : ℂ)
local notation "X" => height U κ ∘ f
local notation "B" => fun i j => a^2 * length (F i ᵥ* cell U κ j)

def rows (i : Fin k) : Slot n → ℂ :=
  if i ∈ s then smearedGluinoRow a (F i) else equationRow a masslessTuning U (F i)

local notation "Q" => rows U a s F
local notation "A" => fun i => Q i ᵥ* cell U κ (f i)

include g h ha

include hr in
theorem position (i : Fin k) : length (A i ᵥ* T) ≤ price a s X r i * B i (f i) := by
  by_cases y : i ∈ s
  · simp only [rows,price,above,below,if_pos y,Function.comp_apply]
    exact smear U κ h _ r hr a _
  simp only [rows,price,above,below,if_neg y,Function.comp_apply]
  exact equation β U g κ h _ r hr a ha _

include hM

theorem assignment (z : balanced a s X M w) :
    ‖w * PairedCells.component U κ Q f‖ ≤ ModeProduct.leading D 0 *
      (M * ∏ i, B i (f i)) := by
  have u (i : Fin k) : 0 ≤ B i (f i) := mul_nonneg (sq_nonneg _) (OrderedBound.positive _)
  apply ModeProduct.optimize _ _ (mul_nonneg hM (Finset.prod_nonneg (fun i _ => u i)))
  intro y hy
  have e := (ModeProduct.word β U g y hy A).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _)
      (fun i _ => position β U g κ h y hy a ha s F f i)) (ModeProduct.product_nonneg _ _))
  rw [Finset.prod_mul_distrib] at e
  rw [norm_mul,pow_zero,div_one]
  refine (mul_le_mul_of_nonneg_left e (norm_nonneg w)).trans ?_
  rw [mul_left_comm,← mul_assoc ‖w‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ratio a ha s X M hM y hy w z) (Finset.prod_nonneg (fun i _ => u i)))
      (ModeProduct.product_nonneg _ _)

end

/-! Sum all sharp assignments using the actual sign symmetry and Parseval. The sole determinant factor is the exact massless vacuum. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)
open HeightLabels (height)
open PairedCells (cell)
variable (h : SharpVariation.separates U κ) (c : ι) (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r
local notation "P" => cell U κ c
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => height U κ c
local notation "m" => max r (Real.sqrt (height U κ c))
variable {k : ℕ} (a : ℝ) (ha : 0 < a) (s : Finset (Fin k))
    (F : Fin k → Slot n → ℂ) (f : Fin k → ι)
    (M : ℝ) (hM : 0 ≤ M) (w : ℂ)
local notation "X" => height U κ ∘ f
local notation "B" => fun i j => a^2 * length (F i ᵥ* cell U κ j)
variable [Fintype ι] (A : Fin k → ℝ) (p : ∀ i, a^2 * length (F i) ≤ A i)
    (z : (Fin k → ℝ) → ℂ)
    (b : ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → balanced a s x M (z x))
local notation "Q" => rows U a s F
local notation "Y" => fun j => z (height U κ ∘ j) * PairedCells.component U κ Q j
local notation "C" => PairedCells.count k * ∏ i, A i

theorem parseval (i : Fin k) : PairedCells.size (B i) = a^2 * length (F i) := by
  rw [PairedCells.size]
  simp only [mul_pow,← Finset.mul_sum,PairedCells.parseval]
  rw [← mul_pow,Real.sqrt_sq (mul_nonneg (sq_nonneg _) (OrderedBound.positive _))]

include g even h ha hM p b in
theorem sum :
    (∑ j, ‖Y j‖) ≤ ModeProduct.leading D 0 * (M * C) := by
  rw [← mul_assoc]
  refine PairedCells.estimate B
    (fun _ _ => mul_nonneg (sq_nonneg _) (OrderedBound.positive _))
    A (fun i => (parseval U κ a F i).trans_le (p i)) _
    (mul_nonneg (ModeProduct.leading_nonneg _ _) hM) Y ?_ ?_
  · intro j t
    exact PairedCells.selection β U g even κ Q j (right_ne_zero_of_mul t)
  intro j
  rw [mul_assoc]
  exact assignment β U g κ h a ha s F j M hM _
    (b _ (fun _ => Real.sqrt_nonneg _))

end

end
end XuGap.HeightBalance
#print axioms XuGap.HeightBalance.above
#print axioms XuGap.HeightBalance.below
#print axioms XuGap.HeightBalance.price
#print axioms XuGap.HeightBalance.balanced
#print axioms XuGap.HeightBalance.nonnegative
#print axioms XuGap.HeightBalance.positive
#print axioms XuGap.HeightBalance.ratio
#print axioms XuGap.HeightBalance.rows
#print axioms XuGap.HeightBalance.position
#print axioms XuGap.HeightBalance.assignment
#print axioms XuGap.HeightBalance.parseval
#print axioms XuGap.HeightBalance.sum
