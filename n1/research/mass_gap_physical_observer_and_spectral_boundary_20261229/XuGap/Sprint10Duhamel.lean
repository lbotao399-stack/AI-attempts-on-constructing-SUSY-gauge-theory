import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.NoncommRing

/-!
Quantitative defect when moving an insertion through a Duhamel derivative.
Take H = i times the Hermitian generator. X and Y include the same i.
This version uses the algebra norm. The trace-ideal proof is in README.
-/

noncomputable section
namespace XuGap.Sprint10
open Set MeasureTheory NormedSpace
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def wave (H : E) (t : ℝ) := NormedSpace.exp ℝ (t • H)

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem sandwich (A X B : E) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖A * X * B‖ ≤ ‖X‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) hb).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem wave_commutator (H Q : E) (hu : ∀ s, ‖wave H s‖ ≤ 1) (t : ℝ) :
    ‖wave H t * Q - Q * wave H t‖ ≤ ‖H * Q - Q * H‖ * |t| := by
  let f (s : ℝ) := wave H s * Q * wave H (t - s)
  let g (s : ℝ) := wave H s * (H * Q - Q * H) * wave H (t - s)
  have hd : ∀ s, HasDerivAt f (g s) s := by
    intro s
    have hl : HasDerivAt (wave H) (wave H s * H) s := hasDerivAt_exp_smul_const H s
    have hr : HasDerivAt (wave H) (H * wave H (t - s)) (t - s) :=
      hasDerivAt_exp_smul_const' H (t - s)
    unfold f g
    convert (hl.mul_const Q).mul (hr.comp_const_sub t s) using 1
    noncomm_ring
  have hb : ∀ s, ‖g s‖ ≤ ‖H * Q - Q * H‖ := fun s => sandwich _ _ _ (hu s) (hu _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) (mem_univ t)
  have h0 : wave H 0 = 1 := by simp [wave]
  simpa only [f, sub_self, sub_zero, h0, mul_one, one_mul, Real.norm_eq_abs] using h

def defect (H Q X Y : E) (t s : ℝ) :=
  wave H s * Y * wave H (t - s) - Q * (wave H s * X * wave H (t - s))

theorem defect_bound (H Q X Y : E) (hu : ∀ s, ‖wave H s‖ ≤ 1) (t s : ℝ) :
    ‖defect H Q X Y t s‖ ≤ ‖Y - Q * X‖ + ‖H * Q - Q * H‖ * |s| * ‖X‖ := by
  have he : defect H Q X Y t s = wave H s * (Y - Q * X) * wave H (t - s) +
      (wave H s * Q - Q * wave H s) * X * wave H (t - s) := by
    unfold defect
    noncomm_ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add (sandwich _ _ _ (hu _) (hu _))
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (hu _)).trans
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (wave_commutator H Q hu s) (norm_nonneg _))

/-- A half in the second moment, from integrating the propagation distance. -/
theorem duhamel_bound (H Q X Y : E) (hu : ∀ s, ‖wave H s‖ ≤ 1) (t : ℝ) :
    ‖∫ u in (0 : ℝ)..1, t • defect H Q X Y t (t*u)‖ ≤
      |t| * ‖Y - Q * X‖ + t^2 / 2 * ‖H * Q - Q * H‖ * ‖X‖ := by
  let a := |t| * ‖Y - Q * X‖
  let b := t^2 * ‖H * Q - Q * H‖ * ‖X‖
  have hbound : ∀ᵐ u ∂volume.restrict (uIoc (0 : ℝ) 1),
      ‖t • defect H Q X Y t (t*u)‖ ≤ a + u*b := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu'
    rw [uIoc_of_le zero_le_one] at hu'
    rw [norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (defect_bound H Q X Y hu t (t*u)) (abs_nonneg t)).trans
    rw [abs_mul, abs_of_pos hu'.1]
    unfold a b
    rw [← sq_abs t]
    exact le_of_eq (by ring)
  have hi : IntervalIntegrable (fun u : ℝ => u*b) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hv := intervalIntegral.norm_integral_le_of_norm_le hbound
    ((intervalIntegrable_const (c := a)).add hi)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id, sub_zero, one_smul] at hv
  simp only [one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
  unfold a b at hv
  rw [abs_of_nonneg (by positivity)] at hv
  apply hv.trans
  exact le_of_eq (by ring)

end XuGap.Sprint10
#print axioms XuGap.Sprint10.sandwich
#print axioms XuGap.Sprint10.wave_commutator
#print axioms XuGap.Sprint10.defect_bound
#print axioms XuGap.Sprint10.duhamel_bound
