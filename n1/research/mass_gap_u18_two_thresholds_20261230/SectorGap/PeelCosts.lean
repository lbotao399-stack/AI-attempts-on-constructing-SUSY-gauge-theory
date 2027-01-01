import SectorGap.ZeroAnchor
import SectorGap.DiskHarnack

/-!
# Necessary costs for every analytic subtraction on the doubled disk

The external multiplier is any zero-free holomorphic function. Remove
all the ordinary zeros before bounding the multiplier at an interior
point. The bound holds at the zeros themselves.
-/

noncomputable section
open Metric Set Recon.Moment
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid

def toll := Real.log (22/19)
def tax : ℝ := 133/13

theorem toll_pos : 0 < toll := Real.log_pos (by norm_num)

theorem charge {n : ℕ} {a : Fin n → ℂ} (ha : ∀ i, ‖a i‖ ≤ 2/3)
    {z : ℂ} (hz : ‖z‖ ≤ 1/8) : ‖value a z‖ ≤ Real.exp (-(toll * n)) := by
  have e : Real.exp (-(toll * n)) = (19/22:ℝ)^n := by
    rw [toll,Real.exp_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num),← inv_pow]
    norm_num
  rw [e]
  apply many
  intro i
  have lo := norm_sub_norm_le (1:ℂ) (conj (a i) * z)
  rw [norm_one,norm_mul,Complex.norm_conj] at lo
  have b := mul_le_mul (ha i) hz (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2/3)
  have p : 0 < ‖1 - conj (a i) * z‖ := by linarith
  rw [factor,norm_div,div_le_iff₀ p]
  linarith [norm_sub_le z (a i),ha i]

namespace Chart
variable {R : ℝ} {A U : ℂ → ℂ} (C : Chart R A)

def bare (R : ℝ) (t : ℂ) := ((2*R:ℝ):ℂ) * t

theorem maps (p : 0 < R) : MapsTo (bare R) (ball 0 1) (ball 0 (2*R)) := by
  intro t ht
  rw [mem_ball_zero_iff] at ht ⊢
  unfold bare
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_lt_mul_of_pos_left ht (by positivity : 0 < 2 * R)).trans_eq (mul_one _)

theorem forward (p : 0 < R) (t : ℂ) : coord R (bare R t) = t := by
  rw [coord,bare,mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]

def left (U : ℂ → ℂ) (t : ℂ) := U (bare R t) * C.H (bare R t)

theorem remove (p : 0 < R) (d : DifferentiableOn ℂ A (ball 0 (2*R)))
    (u : DifferentiableOn ℂ U (ball 0 (2*R)))
    (b : ∀ z ∈ ball (0:ℂ) (2*R), ‖U z * A z‖ ≤ 1) : Schur (C.left U) := by
  have e : DifferentiableOn ℂ (bare R) (ball 0 1) := by unfold bare; fun_prop
  have f : Schur (fun t => U (bare R t) * A (bare R t)) :=
    ⟨(u.mul d).comp e (maps p),fun _ ht => b _ (maps p ht)⟩
  refine Multiplier.peel Finset.univ C.a (fun i => (C.inner i).trans_lt (by norm_num))
    (show DifferentiableOn ℂ (C.left U) (ball 0 1) from (u.mul C.reg).comp e (maps p))
    f (fun t ht => ?_)
  rw [C.split _ (maps p ht),forward p]
  exact mul_left_comm _ _ _

theorem necessary (p : 0 < R) (d : DifferentiableOn ℂ A (ball 0 (2*R)))
    (u : DifferentiableOn ℂ U (ball 0 (2*R)))
    (n : ∀ z ∈ ball (0:ℂ) (2*R), U z ≠ 0)
    (b : ∀ z ∈ ball (0:ℂ) (2*R), ‖U z * A z‖ ≤ 1)
    {D : ℝ} (w : ∃ y : ℝ, |y| ≤ R/4 ∧ Real.exp (-D) ≤ ‖U y * A y‖) :
    (C.n:ℝ) ≤ D / toll ∧
      ∀ z ∈ ball (0:ℂ) R, - (tax * D) ≤ Real.log ‖U z * C.H z‖ ∧
        Real.log ‖U z * C.H z‖ ≤ 0 := by
  obtain ⟨y,hy,ly⟩ := w
  have s := C.remove p d u b
  have g (t : ℂ) (ht : t ∈ ball (0:ℂ) (2/3)) : C.left U t ≠ 0 := by
    refine mul_ne_zero (n _ (maps p (ball_subset_ball (by norm_num : (2:ℝ)/3 ≤ 1) ht)))
      (C.nz _ ?_)
    rw [forward p]
    exact (mem_ball_zero_iff.mp ht).le
  let x := coord R y
  have hx : ‖x‖ ≤ 1/8 := by
    unfold x
    rw [coord_norm p,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    linarith
  have my : (y:ℂ) ∈ ball (0:ℂ) (2*R) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have e : ‖U y * A y‖ = ‖value C.a x‖ * ‖C.left U x‖ := by
    rw [C.split _ my,← norm_mul,left]
    unfold x bare
    rw [back p]
    congr 1
    ring
  have h₁ := unit C.inner (show ‖x‖ < 1 by linarith)
  have h₂ := s.2 x (mem_ball_zero_iff.mpr (by linarith))
  rw [e] at ly
  constructor
  · have l := ly.trans ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans (charge C.inner hx))
    rw [Real.exp_le_exp,neg_le_neg_iff] at l
    rw [le_div_iff₀ toll_pos,mul_comm]
    exact l
  · have h₀ := ly.trans (mul_le_of_le_one_left (norm_nonneg _) h₁)
    have k := Real.log_le_log (Real.exp_pos _) h₀
    rw [Real.log_exp] at k
    intro z hz
    have sz : ‖coord R z‖ ≤ 1/2 := by
      rw [coord_norm p,div_le_iff₀ (by positivity)]
      linarith [mem_ball_zero_iff.mp hz]
    have q := wide s g hx sz
    have l := s.2 (coord R z) (mem_ball_zero_iff.mpr (by linarith))
    have id : C.left U (coord R z) = U z * C.H z := by
      unfold left bare
      rw [back p]
    rw [id] at q l
    exact ⟨by unfold tax; linarith,Real.log_nonpos (norm_nonneg _) l⟩

end Chart
end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.toll_pos
#print axioms SectorGap.ZeroGrid.charge
#print axioms SectorGap.ZeroGrid.Chart.maps
#print axioms SectorGap.ZeroGrid.Chart.forward
#print axioms SectorGap.ZeroGrid.Chart.remove
#print axioms SectorGap.ZeroGrid.Chart.necessary
