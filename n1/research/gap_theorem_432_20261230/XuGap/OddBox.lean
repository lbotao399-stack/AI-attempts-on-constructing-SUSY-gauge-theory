import XuGap.BandColumns
import XuGap.OddBand
import XuGap.ShortTime
import XuGap.SpatialBox

/-!
# Xu C.2. Odd momentum boxes after undoing the time average

Only the external left projection is used in passing from the
spacelike anticommutator to the two-sided compression.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped InnerProductSpace SchwartzMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {n m m' : ℕ} {K K' R M N L C : ℝ}

variable [CompleteSpace H] {b : Fin 3 → ℝ}

theorem OddBand.time_read (a : OddBand H R M N) {D : Spatial → H →L[ℂ] H}
    (hc : Continuous D) (hd : ∀ x, ‖D x‖ ≤ C)
    (P : H →L[ℂ] H) (u v : BandFlow H L) (f : ContDiffBump (0 : ℝ))
    (cov : ∀ x, P * a.A x = ∫ t, f.normed volume t • (u.U t * D x * v.U t))
    {g : Spatial → ℂ} (hg : Integrable g) (w : H) :
    timeAverage f (bandConjugation u v) (∫ x, g x • D x) w =
      P (∫ x, g x • a.A x w) := by
  have hi := spatial_smear_integrable hg hc hd
  have hw := spatial_smear_integrable hg (a.contA w) (M := M * ‖w‖) (fun x =>
    ((a.A x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (a.boundA x) (norm_nonneg _)))
  let T := timeAverage f (bandConjugation u v)
  have he (x : Spatial) : T (D x) = P * a.A x := by
    rw [cov, timeAverage_apply f (bandConjugation_cont u v)]
    rfl
  change T (∫ x, g x • D x) w = _
  rw [← T.integral_comp_comm hi,ContinuousLinearMap.integral_apply (T.integrable_comp hi),
    ← P.integral_comp_comm hw]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul, he, smul_apply, mul_apply_eq_comp, map_smul]

theorem OddBand.remove (a : OddBand H R M N) {D : Spatial → H →L[ℂ] H}
    (hc : Continuous D) (hd : ∀ x, ‖D x‖ ≤ C)
    (P : H →L[ℂ] H) (hp : ‖P‖ ≤ 1) (u v : BandFlow H L)
    (f : ContDiffBump (0 : ℝ)) (hs : 4*L*f.rOut ≤ 1)
    (cov : ∀ x, P * a.A x = ∫ t, f.normed volume t • (u.U t * D x * v.U t))
    (g : 𝓢(Spatial, ℂ)) (hb : ∀ i, 0 < b i) (p : Spatial) :
    ‖∫ x, boxKernel g b p x • D x‖ ≤ 2 * oddConstant R M N g * √(b 0 * b 1 * b 2) := by
  refine (undo_time_smear f u v hs _).trans ?_
  rw [mul_assoc (2 : ℝ) (oddConstant R M N g)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (timeAverage f (bandConjugation u v) (∫ x, boxKernel g b p x • D x)).opNorm_le_bound
    (M := oddConstant R M N g * √(b 0 * b 1 * b 2))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  intro w
  rw [a.time_read hc hd P u v f cov (boxKernel_integrable g hb p).1]
  exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
    (a.box g hb p w))

end XuGap
