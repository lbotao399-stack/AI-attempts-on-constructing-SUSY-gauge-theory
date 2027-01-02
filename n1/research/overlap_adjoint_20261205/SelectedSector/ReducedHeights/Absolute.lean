import KernelOrder.Comparison

/-! Only nonzero heights enter the comparison between the two physical products. Keep the spacing factor from each saturated kernel slot. -/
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

def reduced (i : Fin k) := if x i = 0 then Real.sqrt a else below a s x 0 i

def allowed (w : ℂ) := ‖w‖ * ∏ i, above a s x i ≤ M * ∏ i, reduced a s x i

theorem power (y : ℝ) : (∏ i, if x i = 0 then y else (1:ℝ)) = y^(zeros x) := by
  rw [← Finset.prod_filter,Finset.prod_const,zeros]

include hr occupied

theorem product :
    r^(zeros x) * (∏ i, reduced a s x i) ≤
      (Real.sqrt a)^(zeros x) * ∏ i, below a s x r i := by
  rw [← power x r,← power x (Real.sqrt a),← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod ?_ ?_
  · intro i _
    rw [reduced,below]
    split_ifs <;> positivity
  intro i _
  by_cases e : x i = 0
  · have u := occupied (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩)
    rw [reduced,if_pos e,if_pos e,if_pos e,below,if_pos u,e,Real.sqrt_zero,
      max_eq_left hr.le,mul_comm]
  rw [reduced,if_neg e,if_neg e,if_neg e,one_mul,one_mul,below,below]
  split
  · exact max_le_max hr.le le_rfl
  exact le_rfl

include ha hM in
theorem rate (w : ℂ) (u : allowed a s x M w) :
    ‖w‖ * (∏ i, price a s x r i) ≤
      ((Real.sqrt a)^(zeros x) * M) / r^(zeros x) := by
  unfold price
  rw [Finset.prod_div_distrib,← mul_div_assoc,div_le_div_iff₀
    (Finset.prod_pos (fun i _ => HeightBalance.positive a ha s x r hr i)) (pow_pos hr _)]
  refine (mul_le_mul_of_nonneg_right u (pow_nonneg hr.le _)).trans ?_
  rw [mul_comm (_ * _) (r ^ _),mul_left_comm (r ^ _),mul_comm _ M,mul_assoc M]
  exact mul_le_mul_of_nonneg_left (product a s x r hr occupied) hM

end

/-! Only the occupied zero modes cost a power of the row scale. Optimize at the exact nullity. -/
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
open HeightBalance (rows position parseval)
open KernelOrder (nullity)
local notation "Q" => rows U a s F
local notation "A" => fun i => Q i ᵥ* cell U κ (f i)
local notation "R" => (Real.sqrt a)^(nullity U) * M

include g h ha hM

theorem assignment (z : allowed a s X M w) :
    ‖w * PairedCells.component U κ Q f‖ ≤ ModeProduct.leading D (nullity U) *
      (R * ∏ i, B i (f i)) := by
  have u (i : Fin k) : 0 ≤ B i (f i) := mul_nonneg (sq_nonneg _) (OrderedBound.positive _)
  have pos : 0 ≤ R * ∏ i, B i (f i) := mul_nonneg
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hM) (Finset.prod_nonneg (fun i _ => u i))
  by_cases e : PairedCells.component U κ Q f = 0
  · rw [e,mul_zero,norm_zero]
    exact mul_nonneg (ModeProduct.leading_nonneg _ _) pos
  have sat := KernelOrder.saturated β U g κ h Q f e
  have occ := KernelOrder.only_gluino β U g κ h a ha s F f e
  apply ModeProduct.optimize _ _ pos
  intro y hy
  have t := (ModeProduct.word β U g y hy A).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _)
      (fun i _ => position β U g κ h y hy a ha s F f i)) (ModeProduct.product_nonneg _ _))
  rw [Finset.prod_mul_distrib] at t
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left t (norm_nonneg w)).trans ?_
  rw [mul_left_comm,← mul_assoc ‖w‖]
  have b := rate a ha s X M hM y hy occ w z
  rw [sat] at b
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b
    (Finset.prod_nonneg (fun i _ => u i))) (ModeProduct.product_nonneg D y)).trans_eq ?_
  ring

end

/-! The sum over positive and zero height labels uses the same pairing count. Above the number of gluino slots the entire sum vanishes. -/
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
open HeightBalance (rows position parseval)
open KernelOrder (nullity)
variable [Fintype ι] (A : Fin k → ℝ) (p : ∀ i, a^2 * length (F i) ≤ A i)
    (z : (Fin k → ℝ) → ℂ)
    (b : ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → allowed a s x M (z x))
local notation "Q" => rows U a s F
local notation "Y" => fun j => z (height U κ ∘ j) * PairedCells.component U κ Q j
local notation "C" => PairedCells.count k * ∏ i, A i
local notation "R" => (Real.sqrt a)^(nullity U) * M

include g h ha

theorem vanish (e : s.card < nullity U) :
    (∑ j, ‖Y j‖) = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have y : PairedCells.component U κ Q j = 0 := by
    by_contra t
    exact e.not_ge (KernelOrder.capacity β U g κ h a ha s F j t)
  simp only [y,mul_zero,norm_zero]

include even hM p b in
theorem sum :
    (∑ j, ‖Y j‖) ≤ ModeProduct.leading D (nullity U) * (R * C) := by
  rw [← mul_assoc]
  refine PairedCells.estimate B
    (fun _ _ => mul_nonneg (sq_nonneg _) (OrderedBound.positive _))
    A (fun i => (parseval U κ a F i).trans_le (p i)) _
    (mul_nonneg (ModeProduct.leading_nonneg _ _)
      (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hM)) Y ?_ ?_
  · intro j t
    exact PairedCells.selection β U g even κ Q j (right_ne_zero_of_mul t)
  intro j
  rw [mul_assoc]
  exact assignment β U g κ h a ha s F j M hM _
    (b _ (fun _ => Real.sqrt_nonneg _))

end

end
end XuGap.ReducedHeights
#print axioms XuGap.ReducedHeights.reduced
#print axioms XuGap.ReducedHeights.allowed
#print axioms XuGap.ReducedHeights.power
#print axioms XuGap.ReducedHeights.product
#print axioms XuGap.ReducedHeights.rate
#print axioms XuGap.ReducedHeights.assignment
#print axioms XuGap.ReducedHeights.vanish
#print axioms XuGap.ReducedHeights.sum
