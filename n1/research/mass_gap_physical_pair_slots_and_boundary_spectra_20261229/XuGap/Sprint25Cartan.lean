import XuGap.Sprint25Orbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
The diagonal SU(2) circle at one link and its exact Haar average.
Bounded Borel tests include cutoff indicators with either endpoint convention.
-/
namespace XuGap.Sprint25
open MeasureTheory Set Complex
open XuGap.ActualFiniteSU2OverlapU01
open scoped Real Matrix
noncomputable section

def diagonalPair (z : ℂ) : Mat2 := !![z, 0; 0, star z]

theorem diagonal_special (z : ℂ) (hz : z * star z = 1) :
    diagonalPair z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : star z * z = 1 := by rw [mul_comm, hz]
  simp only [Complex.star_def] at hz h
  constructor
  · change diagonalPair z ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [diagonalPair, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hz, h]
  · simp [diagonalPair, Matrix.det_fin_two, hz]

theorem circle_unit (t : ℝ) : exp (t * I) * star (exp (t * I)) = 1 := by
  rw [Complex.star_def, ← exp_conj, ← exp_add]
  simp

def cartan (t : ℝ) : SU2 :=
  ⟨⟨diagonalPair (exp (t * I)), (diagonal_special _ (circle_unit t)).1⟩,
    (diagonal_special _ (circle_unit t)).2⟩

theorem cartan_continuous : Continuous cartan := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [diagonalPair, ← exp_conj] <;> fun_prop

theorem cartan_zero : cartan 0 = 1 := by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change diagonalPair (exp ((0:ℝ) * I)) = (1 : Mat2)
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [diagonalPair, Matrix.one_apply]

theorem cartan_period : cartan 0 = cartan (2 * π) := by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change diagonalPair (exp ((0:ℝ) * I)) = diagonalPair (exp (((2 * π : ℝ):ℂ) * I))
  simp [exp_two_pi_mul_I]

theorem cartan_add (s t : ℝ) : cartan (s+t) = cartan s * cartan t := by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change diagonalPair (exp (((s+t : ℝ):ℂ) * I)) =
    diagonalPair (exp (s * I)) * diagonalPair (exp (t * I))
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [diagonalPair, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_add, exp_add, mul_comm]

variable {n : ℕ}

/-- Unnormalized circle integration yields exactly the period times the original
integral. The original gauge, cofactor and any history likelihood belong in F. -/
theorem cartan_average (e : Link n) (F : Config n → ℝ) (hf : Measurable F)
    (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C) :
    (∫ U, ∫ t in Ioc 0 (2 * π), F (shiftLink e (cartan t) U) ∂volume ∂linkMeasure n)
      = (2 * π) * ∫ U, F U ∂linkMeasure n := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hc : Continuous (fun p : Config n × ℝ => shiftLink e (cartan p.2) p.1) := by
    apply continuous_pi
    intro i
    by_cases h : i = e
    · simp only [shiftLink_apply, h, if_true]
      exact (cartan_continuous.comp continuous_snd).mul ((continuous_apply e).comp continuous_fst)
    simp only [shiftLink_apply, h, if_false]
    exact (continuous_apply i).comp continuous_fst
  have hi : Integrable (Function.uncurry (fun U t => F (shiftLink e (cartan t) U)))
      ((linkMeasure n).prod (volume.restrict (Ioc 0 (2 * π)))) :=
    (integrable_const C).mono' (hf.comp hc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hC _)
  rw [integral_integral_swap hi]
  simp only [integral_shiftLink, setIntegral_const,
    Real.volume_real_Ioc_of_le (show (0:ℝ) ≤ 2 * π by positivity), sub_zero, smul_eq_mul]

end
end XuGap.Sprint25
#print axioms XuGap.Sprint25.diagonal_special
#print axioms XuGap.Sprint25.circle_unit
#print axioms XuGap.Sprint25.cartan_continuous
#print axioms XuGap.Sprint25.cartan_zero
#print axioms XuGap.Sprint25.cartan_period
#print axioms XuGap.Sprint25.cartan_add
#print axioms XuGap.Sprint25.cartan_average
