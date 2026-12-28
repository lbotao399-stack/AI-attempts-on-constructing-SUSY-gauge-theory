import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A finite bound for two separated profiles

The energy of one covariant lattice difference bounds the total
variation of the squared point norm. Four translates of a profile
can therefore read every unit vector in the low subspace.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private theorem square_jump (x y n C : ℝ) :
    4 * n * C * |x^2 - y^2| ≤ 4 * n^2 * (x-y)^2 + 2*C^2*(x^2 + y^2) := by
  rcases le_total 0 (x^2-y^2) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (2*n*(x-y) - C*(x+y)), sq_nonneg (C*(x-y))]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (2*n*(x-y) + C*(x+y)), sq_nonneg (C*(x-y))]

theorem density_variation (σ : Equiv.Perm ι) (u : ι → E)
    (T : ι → E → E) (iso : ∀ i x, ‖T i x‖ = ‖x‖) {n C : ℝ} (hn : 0 < n) (hC : 0 < C)
    (grad : n^2 * (∑ i, ‖T i (u (σ i)) - u i‖^2) ≤ C^2 * ∑ i, ‖u i‖^2) :
    n * (∑ i, |‖u (σ i)‖^2 - ‖u i‖^2|) ≤ 2*C * ∑ i, ‖u i‖^2 := by
  have step (i : ι) :
      4*n*C * |‖u (σ i)‖^2 - ‖u i‖^2| ≤
        4*n^2 * ‖T i (u (σ i)) - u i‖^2 + 2*C^2 * (‖u (σ i)‖^2 + ‖u i‖^2) := by
    have h := abs_norm_sub_norm_le (T i (u (σ i))) (u i)
    rw [iso] at h
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    exact (square_jump _ _ _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left h' (show 0 ≤ 4*n^2 by positivity)) _)
  have tot := Finset.sum_le_sum (s := univ) (fun i _ => step i)
  simp only [sum_add_distrib, ←mul_sum] at tot
  rw [Equiv.sum_comp σ (fun i => ‖u i‖ ^ 2)] at tot
  apply le_of_mul_le_mul_left _ (show 0 < 4*C by positivity)
  linarith

theorem profile_step (σ : Equiv.Perm ι) (w f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (∑ i, f (σ i) * w i) ≤ (∑ i, f i * w i) + (∑ i, |w (σ i) - w i|) := by
  rw [←Equiv.sum_comp σ (fun i => f i * w i), ←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (le_abs_self (w i - w (σ i))) (hf (σ i)).1
  rw [abs_sub_comm] at h
  have h' := mul_le_mul_of_nonneg_right (hf (σ i)).2 (abs_nonneg (w (σ i) - w i))
  linarith

theorem profile_shift (σ : Equiv.Perm ι) (w f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (k : ℕ) :
    (∑ i, f ((σ : ι → ι)^[k] i) * w i) ≤
      (∑ i, f i * w i) + k * (∑ i, |w (σ i) - w i|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := profile_step σ w (fun i => f ((σ : ι → ι)^[k] i)) (fun i => hf _)
    simp only [Function.iterate_succ_apply, Nat.cast_succ]
    linarith

def covers (σ : Equiv.Perm ι) (k : ℕ) (f : ι → ℝ) : Prop :=
  ∀ i, 1 ≤ f i + f ((σ : ι → ι)^[k] i) + f ((σ : ι → ι)^[2*k] i) +
    f ((σ : ι → ι)^[3*k] i)

theorem four_reads (σ : Equiv.Perm ι) (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {k : ℕ}
    (cover : covers σ k f) :
    (∑ i, w i) ≤ 4 * (∑ i, f i * w i) + 6*k * (∑ i, |w (σ i) - w i|) := by
  have e := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_right (cover i) (hw i))
  simp only [one_mul, add_mul, sum_add_distrib] at e
  have a := profile_shift σ w f hf k
  have b := profile_shift σ w f hf (2*k)
  have c := profile_shift σ w f hf (3*k)
  push_cast at b c
  linarith

theorem captured (σ : Equiv.Perm ι) (u : ι → E)
    (T : ι → E → E) (iso : ∀ i x, ‖T i x‖ = ‖x‖) {n C : ℝ} (hn : 0 < n) (hC : 0 < C)
    (grad : n^2 * (∑ i, ‖T i (u (σ i)) - u i‖^2) ≤ C^2 * ∑ i, ‖u i‖^2)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {k : ℕ} (cover : covers σ k f)
    (scale : 24 * k * C ≤ n) :
    (∑ i, ‖u i‖^2) / 8 ≤ ∑ i, f i * ‖u i‖^2 := by
  have v := density_variation σ u T iso hn hC grad
  have b := four_reads σ (fun i => ‖u i‖^2) f (fun _ => sq_nonneg _) hf cover
  have c := mul_le_mul_of_nonneg_right scale
    (show (0:ℝ) ≤ ∑ i, ‖u i‖^2 from sum_nonneg fun _ _ => sq_nonneg _)
  have r := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 12 * k by positivity)
  have t := mul_le_mul_of_nonneg_left b hn.le
  apply le_of_mul_le_mul_left _ hn
  linarith

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.density_variation
#print axioms XuGap.MagneticGrid.profile_step
#print axioms XuGap.MagneticGrid.profile_shift
#print axioms XuGap.MagneticGrid.four_reads
#print axioms XuGap.MagneticGrid.captured
#print axioms XuGap.MagneticGrid.square_jump
