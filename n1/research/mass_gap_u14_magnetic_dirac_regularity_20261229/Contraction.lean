import Regularity.Frequency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Clifford contraction and one additional moment on the integer lattice
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory


open Finset
open XuGap.NativePTransitions947 (Shift)

def square (k : Shift) : ℝ := ∑ i, (k i:ℝ)^2

theorem square_pos (k : Shift) : 0 ≤ square k := sum_nonneg fun _ _ => sq_nonneg _

theorem component_norm (k : Shift) (i : Fin 4) : |(k i:ℝ)| ≤ ‖k‖ := by
  rw [←Real.norm_eq_abs,Int.norm_cast_real]
  exact norm_le_pi_norm k i

theorem cube_inside (k : Shift) : ‖k‖^2 ≤ square k := by
  have h (i : Fin 4) : ‖k i‖^2 ≤ square k := by
    rw [←Int.norm_cast_real,Real.norm_eq_abs,sq_abs]
    exact single_le_sum (f:=fun j => (k j:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have t : ‖k‖ ≤ Real.sqrt (square k) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      Real.le_sqrt_of_sq_le (h i)
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq (Real.sq_sqrt (square_pos _))

theorem weight_sq (k : Shift) : height k ^ 2 ≤ 2*(1+square k) := by
  rw [height]
  nlinarith only [cube_inside k,sq_nonneg (1-‖k‖)]

theorem contracting {a : ℂ} {b : Fin 4 → Fin 4 → ℂ}
    (h : ∀ i j, b i j + b j i = if i=j then 2*a else 0) (k : Shift) :
    (∑ i, (k i:ℂ) * ∑ j, (k j:ℂ) * b i j) = (square k:ℂ)*a := by
  let t (i j : Fin 4) := (k i:ℂ)*((k j:ℂ)*b i j)
  have m : (∑ i, ∑ j, t i j) = ∑ i, ∑ j, t j i := sum_comm
  have d (i : Fin 4) : ∑ j, (t i j + t j i) = (k i:ℂ)^2*(2*a) := by
    rw [sum_eq_single i]
    · have q := h i i
      rw [if_pos rfl] at q
      unfold t
      linear_combination (k i:ℂ)^2*q
    · intro j _ ne
      have q := h i j
      rw [if_neg ne.symm] at q
      unfold t
      linear_combination (k i:ℂ)*(k j:ℂ)*q
    · simp
  have z := sum_congr (s₁:=univ) rfl (fun i _ => d i)
  simp only [sum_add_distrib] at z
  rw [←m,←sum_mul] at z
  simp only [mul_sum,square,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast]
  unfold t at z
  linear_combination z/2

theorem contract_bound {a : ℂ} {b : Fin 4 → Fin 4 → ℂ} {c : Fin 4 → ℂ} {k : Shift}
    (eq : ∀ i j, b i j + b j i = if i=j then 2*a else 0)
    (row : ∀ i, c i = 2 * (Real.pi:ℂ) * Complex.I * ∑ j, (k j:ℂ) * b i j) :
    square k * ‖a‖ ≤ height k * ∑ i, ‖c i‖ := by
  have r : (∑ i, (k i:ℂ)*c i) =
      2 * (Real.pi:ℂ) * Complex.I * ((square k:ℂ)*a) := by
    rw [←contracting eq k,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [row i,mul_left_comm]
  have g := norm_sum_le univ (fun i => (k i:ℂ)*c i)
  rw [r] at g
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (square_pos k),
    abs_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one,Complex.norm_two] at g
  have z : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
  refine (le_mul_of_one_le_left (mul_nonneg (square_pos _) (norm_nonneg _)) z).trans (g.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right ((component_norm k i).trans
    (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)

#print axioms XuGap.MagneticGrid.Regularity.square
#print axioms XuGap.MagneticGrid.Regularity.square_pos
#print axioms XuGap.MagneticGrid.Regularity.component_norm
#print axioms XuGap.MagneticGrid.Regularity.cube_inside
#print axioms XuGap.MagneticGrid.Regularity.weight_sq
#print axioms XuGap.MagneticGrid.Regularity.contracting
#print axioms XuGap.MagneticGrid.Regularity.contract_bound

end XuGap.MagneticGrid.Regularity
