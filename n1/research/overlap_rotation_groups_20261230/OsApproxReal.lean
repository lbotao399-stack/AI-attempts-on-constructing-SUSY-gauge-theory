import OsSimpleClaim

/-!
# Polynomial approximation with fixed endpoints and a nonzero polynomial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
open Polynomial

theorem weight_bound (t : I) : 0 ≤ (t : ℝ) * (1-t) ∧ (t : ℝ) * (1-t) ≤ 1 := by
  have y := t.property
  exact ⟨mul_nonneg y.1 (sub_nonneg.mpr y.2),by nlinarith [y.1,y.2]⟩

theorem weight_positive (t : I) (a : t ≠ 0) (b : t ≠ 1) : 0 < (t : ℝ) * (1-t) := by
  have q : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun m => a (Subtype.ext m.symm))
  have r : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun m => b (Subtype.ext m))
  exact mul_pos q (sub_pos.mpr r)

theorem affine_correction {f : I → ℝ} (h : Continuous f) {δ : ℝ} (p : 0 < δ) :
    ∃ q : ℝ[X], q.eval 0 = f 0 ∧ q.eval 1 = f 1 ∧
      ∀ t : I, |q.eval (t:ℝ) - f t| < 3*δ := by
  let F : C(I,ℝ) := ⟨f,h⟩
  obtain ⟨P,e⟩ := exists_polynomial_near_continuousMap 0 1 F δ p
  have j (t : I) : |P.eval (t:ℝ) - f t| < δ := by
    exact ((P.toContinuousMapOn _ - F).norm_coe_le_norm t).trans_lt e
  let a := f 0 - P.eval 0
  let b := f 1 - P.eval 1
  have m : |a| < δ := by rw [show a = f 0 - P.eval 0 from rfl,abs_sub_comm];exact j 0
  have n : |b| < δ := by rw [show b = f 1 - P.eval 1 from rfl,abs_sub_comm];exact j 1
  refine ⟨P + C a * (1-X) + C b * X,by simp [a],by simp [b],?_⟩
  intro t
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
  have z := t.property
  have u : |a * (1-(t:ℝ))| < δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr z.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (by linarith [z.1])) m
  have v : |b * (t:ℝ)| < δ := by
    rw [abs_mul,abs_of_nonneg z.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) z.2) n
  rw [abs_lt] at u v
  have w := abs_lt.mp (j t)
  rw [abs_lt]
  constructor <;> linarith

theorem nonzero_interpolant {f : I → ℝ} (h : Continuous f) {δ : ℝ} (p : 0 < δ) :
    ∃ q : ℝ[X], q ≠ 0 ∧ q.eval 0 = f 0 ∧ q.eval 1 = f 1 ∧
      ∀ t : I, |q.eval (t:ℝ) - f t| < 4*δ := by
  obtain ⟨P,a,b,y⟩ := affine_correction h p
  by_cases e : P = 0
  · subst P
    simp only [eval_zero] at a b y
    refine ⟨C δ * (X * (1-X)),?_,by simp [a.symm],by simp [b.symm],?_⟩
    · intro m
      have q := congrArg (fun z : ℝ[X] => z.eval (1/2)) m
      simp only [eval_mul,eval_C,eval_X,eval_sub,eval_one,eval_zero] at q
      linarith
    · intro t
      simp only [eval_mul,eval_C,eval_X,eval_sub,eval_one]
      have v := abs_lt.mp (y t)
      have j := mul_nonneg p.le (weight_bound t).1
      have k := mul_le_of_le_one_right p.le (weight_bound t).2
      rw [abs_lt]
      constructor <;> linarith
  exact ⟨P,e,a,b,fun t => lt_trans (y t) (by linarith)⟩

#print axioms OsReflection.weight_bound
#print axioms OsReflection.weight_positive
#print axioms OsReflection.affine_correction
#print axioms OsReflection.nonzero_interpolant
end OsReflection
