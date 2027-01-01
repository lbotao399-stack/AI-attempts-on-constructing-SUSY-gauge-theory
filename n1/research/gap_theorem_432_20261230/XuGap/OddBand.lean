import MassGapBootstrap
import XuGap.OddAnticommutator
import XuGap.SpatialDilation

/-!
# The box bound before removal of the time average

The field has been smeared in time. The norm constants concern the
field and its adjoint acting on a bounded-energy input. No projection
is inserted between the two operators of the graded commutator.
-/

noncomputable section

open MeasureTheory Real Filter

open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R M N : ℝ}

structure OddBand (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R M N : ℝ) where
  A : Spatial → H →L[ℂ] H
  B : Spatial → H →L[ℂ] H
  contA : ∀ v, Continuous (fun x => A x v)
  contB : ∀ v, Continuous (fun x => B x v)
  boundA : ∀ x, ‖A x‖ ≤ M
  boundB : ∀ x, ‖B x‖ ≤ N
  locality : ∀ x y, R < ‖y-x‖ → ∀ v, ⟪A x v,A y v⟫_ℂ + ⟪B y v,B x v⟫_ℂ = 0

theorem spatial_smear_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : Spatial → ℂ} (hf : Integrable f) {A : Spatial → F}
    (hc : Continuous A) (h : ∀ x, ‖A x‖ ≤ M) :
    Integrable (fun x => f x • A x) := by
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

theorem spatial_smear_conj {f : Spatial → ℂ} (hf : Integrable f) (hc : Continuous f) :
    Integrable (fun x => conj (f x)) := by
  refine hf.norm.mono' hc.star.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact le_of_eq (RCLike.norm_conj (f x))

theorem band_pair_bound {A : Spatial → H →L[ℂ] H} (ha : ∀ x, ‖A x‖ ≤ M)
    (x y : Spatial) (v : H) : ‖⟪A x v,A y v⟫_ℂ‖ ≤ M^2 * ‖v‖^2 := by
  have h (z : Spatial) : ‖A z v‖ ≤ M * ‖v‖ :=
    ((A z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (ha z) (norm_nonneg v))
  rw [← mul_pow,sq]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (h x) (h y) (norm_nonneg _) ((norm_nonneg _).trans (h x)))

theorem OddBand.anticommutator (a : OddBand H R M N) (x y : Spatial) (v : H) :
    ‖⟪a.A x v,a.A y v⟫_ℂ + ⟪a.B y v,a.B x v⟫_ℂ‖ ≤ (M^2 + N^2) * ‖v‖^2 := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (band_pair_bound a.boundA x y v)
    (band_pair_bound a.boundB y x v))

variable [CompleteSpace H] {b : Fin 3 → ℝ}

theorem OddBand.spatial (a : OddBand H R M N) {f : Spatial → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hf2 : Integrable (fun x => ‖f x‖^2)) (v : H) :
    ‖∫ x, f x • a.A x v‖^2 ≤
      (M^2 + N^2) * ‖v‖^2 * (volume.real (Metric.closedBall (0 : Spatial) R) * ∫ x, ‖f x‖^2) :=
  odd_spatial_sq (A := fun x => a.A x v) (B := fun x => a.B x v)
    (by positivity) (fun x y h => a.locality x y h v) (fun x y => a.anticommutator x y v)
    hc hf2 (spatial_smear_integrable hf (a.contA v) (M := M * ‖v‖) fun x =>
      ((a.A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.boundA x) (norm_nonneg _)))
    (a.contA v) (spatial_smear_integrable (spatial_smear_conj hf hc) (a.contB v)
      (M := N * ‖v‖) fun x =>
      ((a.B x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.boundB x) (norm_nonneg _)))
    (a.contB v)

def oddConstant (R M N : ℝ) (g : 𝓢(Spatial, ℂ)) : ℝ :=
  √((M^2 + N^2) * (volume.real (Metric.closedBall (0 : Spatial) R) * ∫ x, ‖g x‖^2))

theorem OddBand.box (a : OddBand H R M N) (g : 𝓢(Spatial, ℂ))
    (hb : ∀ i, 0 < b i) (p : Spatial) (v : H) :
    ‖∫ x, boxKernel g b p x • a.A x v‖ ≤ oddConstant R M N g * √(b 0 * b 1 * b 2) * ‖v‖ := by
  obtain ⟨hi,hi2⟩ := boxKernel_integrable g hb p
  have h := a.spatial (boxKernel_cont _ _ _) hi hi2 v
  rw [boxKernel_square g hb p] at h
  have hv : 0 ≤ volume.real (Metric.closedBall (0 : Spatial) R) := ENNReal.toReal_nonneg
  have hg : 0 ≤ ∫ x, ‖g x‖^2 := integral_nonneg fun _ => sq_nonneg _
  unfold oddConstant
  refine le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)).le]
  ring

end XuGap
