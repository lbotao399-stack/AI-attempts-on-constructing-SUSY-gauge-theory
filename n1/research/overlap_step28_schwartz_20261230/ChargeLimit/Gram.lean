import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite real Gram estimate. The zero row-sum identity is needed
only where the coefficient is nonzero. The Gram entries may have either
sign and nothing is assumed about independence on neighbouring cells. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit.Gram

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι} {D : ℕ} {N : ι → ι → Prop} {Z Y : ι → E} {c : ι → ℝ}

def Sparse (N : ι → ι → Prop) (D : ℕ) : Prop :=
  ∀ i, ∃ t : Finset ι, t.card ≤ D ∧ ∀ j, N i j → j ∈ t

def Band (s : Finset ι) (N : ι → ι → Prop) (Z : ι → E) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬N i j → ⟪Z i, Z j⟫_ℝ = 0

def Rows (s : Finset ι) (Z : ι → E) (c : ι → ℝ) : Prop :=
  ∀ i ∈ s, c i ≠ 0 → ⟪Z i, ∑ j ∈ s, Z j⟫_ℝ = 0

theorem sparse_row (d : Sparse N D) {f : ι → ι → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h₀ : ∀ i ∈ s, ∀ j ∈ s, ¬N i j → f i j = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, N i j → f i j ≤ B) (i : ι) (hi : i ∈ s) :

    ∑ j ∈ s, f i j ≤ D * B := by
  classical
  obtain ⟨t,ht,hN⟩ := d i
  have he : ∑ j ∈ s, f i j = ∑ j ∈ s ∩ t, f i j := by
    apply (Finset.sum_subset Finset.inter_subset_left _).symm
    exact fun j hj hj' => h₀ i hi j hj fun hn => hj' (Finset.mem_inter.mpr ⟨hj,hN j hn⟩)
  rw [he]
  calc
    _ ≤ ∑ _j ∈ s ∩ t, B := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_inter.mp hj).1
      by_cases hn : N i j
      · exact h i hi j hj' hn
      · rw [h₀ i hi j hj' hn]; exact hb
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans ht) hb

theorem sparse_sum (d : Sparse N D) {f : ι → ι → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h₀ : ∀ i ∈ s, ∀ j ∈ s, ¬N i j → f i j = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, N i j → f i j ≤ B) :
    ∑ i ∈ s, ∑ j ∈ s, f i j ≤ (s.card:ℝ) * D * B := by
  classical
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  exact sparse_row d hb h₀ h i hi

lemma unweighted (d : Sparse N D) (b : Band s N Y) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ s, ‖Y i‖ ≤ B) : ‖∑ i ∈ s, Y i‖^2 ≤ (s.card:ℝ) * D * B^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  apply sparse_sum d (sq_nonneg _) b
  intro i hi j hj _
  rw [sq]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h i hi) (h j hj) (norm_nonneg _) hb))

/-- No estimate is needed at the edge of the auxiliary grid. The
extension by a collar is precisely what permits the row identity on
the support of c. -/
theorem rows_energy (a : Rows s Z c) :
    ‖∑ i ∈ s, c i • Z i‖^2 =
    ∑ i ∈ s, ∑ j ∈ s, (-(c i - c j)^2 / 2) * ⟪Z i, Z j⟫_ℝ := by
  have hr : ∑ i ∈ s, ∑ j ∈ s, (c i ^ 2 / 2) * ⟪Z i,Z j⟫_ℝ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum,← inner_sum]
    by_cases he : c i = 0
    · simp [he]
    · rw [a i hi he,mul_zero]
  have hc : ∑ i ∈ s, ∑ j ∈ s, (c j ^ 2 / 2) * ⟪Z i,Z j⟫_ℝ = 0 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ i j, (c i ^ 2 / 2) * ⟪Z j,Z i⟫_ℝ =
      (c i ^ 2 / 2) * ⟪Z i,Z j⟫_ℝ from fun _ _ => by rw [real_inner_comm]]
    exact hr
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right]
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, (-(c i - c j)^2 / 2) * ⟪Z i,Z j⟫_ℝ)
        + (∑ i ∈ s, ∑ j ∈ s, (c i ^ 2 / 2) * ⟪Z i,Z j⟫_ℝ)
        + (∑ i ∈ s, ∑ j ∈ s, (c j ^ 2 / 2) * ⟪Z i,Z j⟫_ℝ) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = _ := by rw [hr,hc,add_zero,add_zero]

theorem weighted (d : Sparse N D) (b : Band s N Z) (r : Rows s Z c)
    {M L : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖Z i‖ ≤ M)
    (hc : ∀ i ∈ s, ∀ j ∈ s, N i j → |c i - c j| ≤ L) :
    ‖∑ i ∈ s, c i • Z i‖^2 ≤ (s.card:ℝ) * D * (L*M)^2 := by
  rw [rows_energy r]
  apply sparse_sum d (sq_nonneg _)
  · intro i hi j hj hn
    rw [b i hi j hj hn,mul_zero]
  · intro i hi j hj hn
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_pow]
    apply mul_le_mul _ _ (abs_nonneg _) (sq_nonneg _)
    · rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
      refine (half_le_self (sq_nonneg _)).trans ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i hi j hj hn) 2
    · rw [sq]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (h i hi) (h j hj) (norm_nonneg _) hM)

/-- Quantitative estimate with constants displayed. Dimensional scaling
is isolated from the finite-dimensional identity. -/
theorem cube_bound {v : E} {A B C M R e : ℝ} (hR : 0 < R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (he : 0 ≤ e)
    (d : Sparse N D) (bs : (s.card:ℝ) ≤ A * R^3)
    (bY : Band s N Y) (bZ : Band s N Z) (r : Rows s Z c)
    (hY : ∀ i ∈ s, ‖Y i‖ ≤ B * (e / R^2))
    (hZ : ∀ i ∈ s, ‖Z i‖ ≤ M)
    (hc : ∀ i ∈ s, ∀ j ∈ s, N i j → |c i - c j| ≤ C * (e / R^2))
    (hv : v = ∑ i ∈ s, (Y i + c i • Z i)) :
    ‖v‖ ≤ (Real.sqrt (2*A*D*(B^2 + (C*M)^2)) / Real.sqrt R) * e := by
  rw [hv,Finset.sum_add_distrib]
  have hy := unweighted d bY (by positivity) hY
  have hz := weighted d bZ r hM hZ hc
  have hsum := norm_add_le (∑ i ∈ s, Y i) (∑ i ∈ s, c i • Z i)
  apply hsum.trans
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 2 * ((s.card:ℝ) * D * (B * (e / R^2))^2 +
             (s.card:ℝ) * D * (C * (e / R^2) * M)^2) := by
        nlinarith [sq_nonneg (‖∑ i ∈ s, Y i‖ - ‖∑ i ∈ s, c i • Z i‖)]
    _ ≤ 2 * ((A * R^3) * D * (B * (e / R^2))^2 +
             (A * R^3) * D * (C * (e / R^2) * M)^2) := by gcongr
    _ = _ := by
      rw [mul_pow (Real.sqrt _ / _),div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hR.le]
      field_simp

end ChargeLimit.Gram
