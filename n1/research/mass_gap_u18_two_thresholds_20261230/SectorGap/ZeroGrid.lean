import SectorGap.MonicGrid

/-!
# Reading the number of Blaschke factors on an inner interval

The product uses multiplicities. It can be tiny at one prescribed
coupling. The grid supplies a witness without knowing the positions
of the zeros. All estimates include the constant product.
-/

noncomputable section
open Recon.Moment
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid

variable {n : ℕ} {a : Fin n → ℂ}

def value (a : Fin n → ℂ) (z : ℂ) := ∏ i, factor (a i) z

theorem many {f : Fin n → ℂ} {L : ℝ} (w : ∀ i, ‖f i‖ ≤ L) :
    ‖∏ i, f i‖ ≤ L^n := by
  rw [norm_prod]
  have s := Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (f i))
    (fun i _ => w i)
  simpa using s

theorem unit (ha : ∀ i, ‖a i‖ ≤ 2/3) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖value a z‖ ≤ 1 := by
  rw [← one_pow n]
  apply many
  intro i
  have h := ha i
  have p := norm_pos_iff.mpr (den_ne (a := a i) (by linarith) hz)
  rw [factor,norm_div,div_le_iff₀ p,one_mul]
  have q : 0 ≤ (1 - ‖a i‖^2) * (1 - ‖z‖^2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg (a i),norm_nonneg z]
  exact le_of_sq_le_sq (by rw [square]; linarith) p.le

theorem small (ha : ∀ i, ‖a i‖ ≤ 2/3) {z : ℂ} (hz : ‖z‖ ≤ 1/16) :
    ‖value a z‖ ≤ (4/5:ℝ)^n := by
  apply many
  intro i
  have lo := norm_sub_norm_le (1:ℂ) (conj (a i) * z)
  rw [norm_one,norm_mul,Complex.norm_conj] at lo
  have tri := norm_sub_le z (a i)
  have b : ‖a i‖ * ‖z‖ ≤ (2/3:ℝ) * (1/16) :=
    mul_le_mul (ha i) hz (norm_nonneg _) (by norm_num)
  have p : 0 < ‖1 - conj (a i) * z‖ := by linarith
  rw [factor,norm_div,div_le_iff₀ p]
  linarith [ha i]

theorem multiply (ha : ∀ i, ‖a i‖ ≤ 2/3) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖MonicGrid.monic a z‖ ≤ ‖value a z‖ * 2^n := by
  let d (i : Fin n) := 1 - conj (a i) * z
  have e : MonicGrid.monic a z = value a z * ∏ i, d i := by
    rw [MonicGrid.monic,value,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      (div_mul_cancel₀ _ (den_ne ((ha i).trans_lt (by norm_num)) hz)).symm
  rw [e,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply many
  intro i
  apply le_trans (norm_sub_le _ _)
  rw [norm_one,norm_mul,Complex.norm_conj]
  have b := mul_le_mul (ha i) hz.le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2/3)
  linarith

def loss : ℝ := 1 + Real.log 64
def gain : ℝ := Real.log (5/4)

theorem loss_pos : 0 < loss := add_pos one_pos (Real.log_pos (by norm_num))
theorem gain_pos : 0 < gain := Real.log_pos (by norm_num)

theorem gain_exact (n : ℕ) : (4/5:ℝ)^n = Real.exp (-(gain * n)) := by
  rw [gain,Real.exp_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num),← inv_pow]
  norm_num

theorem witness (ha : ∀ i, ‖a i‖ ≤ 2/3) :
    ∃ k ≤ n, let t := (k:ℝ) / (16 * (n:ℝ))
             0 ≤ t ∧ t ≤ 1/16 ∧ Real.exp (-(loss * n)) ≤ ‖value a t‖ := by
  obtain ⟨k,hk,g⟩ := MonicGrid.grid a
  let t := (k:ℝ) / (16 * (n:ℝ))
  have t₀ : 0 ≤ t := by unfold t; positivity
  have b : t ≤ 1/16 := by
    by_cases h : n = 0
    · simp [t,h]
    unfold t
    rw [div_le_iff₀ (by positivity)]
    have h₁ : (k:ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have m := multiply ha (z := (t:ℂ)) (by
    rw [Complex.norm_real,Real.norm_of_nonneg t₀]; linarith)
  refine ⟨k,hk,t₀,b,?_⟩
  have e : Real.exp (-(loss * n)) * 2^n = (Real.exp (-1) / 32)^n := by
    rw [show -(loss * (n:ℝ)) = n * (-1 - Real.log 64) by unfold loss; ring,
      Real.exp_nat_mul,← mul_pow,Real.exp_sub,Real.exp_log (by norm_num)]
    congr 1
    ring
  apply (mul_le_mul_iff_of_pos_right (by positivity : (0:ℝ) < 2^n)).mp
  rw [e]
  exact g.trans m

end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.many
#print axioms SectorGap.ZeroGrid.unit
#print axioms SectorGap.ZeroGrid.small
#print axioms SectorGap.ZeroGrid.multiply
#print axioms SectorGap.ZeroGrid.loss_pos
#print axioms SectorGap.ZeroGrid.gain_pos
#print axioms SectorGap.ZeroGrid.gain_exact
#print axioms SectorGap.ZeroGrid.witness
