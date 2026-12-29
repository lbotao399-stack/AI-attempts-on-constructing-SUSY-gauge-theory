import MovingHeight
import MovingSolve

/-! The actual rational spectral multiplier in Sources (1).
The kernel coercivity proof uses the original closed spectral cut. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

def factor (h e : ℝ) := e / (e+h^2)

def smooth (h : ℝ) := spec (energyFrame U) (fun i => factor h (energyEigen U i))

def action (h : ℝ) := Matrix.toEuclideanLin (smooth U h)

variable (h : ℝ)

theorem smooth_star : star (smooth U h) = smooth U h := by
  unfold smooth spec
  have he : ∀ f : Slot n → ℝ, star (Matrix.diagonal (fun i => (f i:ℂ))) =
      Matrix.diagonal (fun i => (f i:ℂ)) := by
    intro f
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.star_eq_conjTranspose]
    · simp [Matrix.star_eq_conjTranspose,hij,Ne.symm hij]
  rw [star_mul,star_mul,star_star,he,mul_assoc]

theorem smooth_whole (c : ℝ) :
    smooth U h * heightProjection U c =
      ((factor h (c^2) : ℝ) : ℂ) • heightProjection U c := by
  unfold smooth heightProjection energyMask
  rw [spec_mul _ (energyFrame_unitary_left U),← spec_smul]
  apply congrArg (spec (energyFrame U))
  funext i
  by_cases he : energyEigen U i = c^2 <;> simp [he]

theorem action_eigen (i : Slot n) :
    action U h (basis U i) = (factor h (energy U i) : ℂ) • basis U i := by
  have a : star (energyFrame U) *ᵥ ⇑(basis U i) = Pi.single i 1 :=
    (energy_positive U).1.star_eigenvectorUnitary_mulVec i
  have b : energyFrame U *ᵥ Pi.single i 1 = ⇑(basis U i) :=
    (energy_positive U).1.eigenvectorUnitary_mulVec i
  apply PiLp.ext
  intro j
  change (smooth U h *ᵥ ⇑(basis U i)) j = (factor h (energy U i) : ℂ) * (basis U i) j
  unfold smooth spec
  rw [← Matrix.mulVec_mulVec,a,← Matrix.mulVec_mulVec,Matrix.diagonal_mulVec_single,
    ← smul_eq_mul,Pi.single_smul',Matrix.mulVec_smul,b]
  rfl

theorem action_coord (x : Fine n) (i : Slot n) :
    (basis U).repr (action U h x) i =
      (factor h (energy U i) : ℂ) * (basis U).repr x i := by
  have e : LinearMap.adjoint (action U h) = action U h := by
    unfold action
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact congrArg Matrix.toEuclideanLin (smooth_star U h)
  rw [OrthonormalBasis.repr_apply_apply,← LinearMap.adjoint_inner_left,e,
    action_eigen,inner_smul_left,Complex.conj_ofReal,OrthonormalBasis.repr_apply_apply]

theorem factor_bounds {e : ℝ} (hh : 0 < h) (he : 0 ≤ e) :
    0 ≤ factor h e ∧ factor h e ≤ 1 := by
  unfold factor
  exact ⟨by positivity,(div_le_one (by positivity : 0 < e+h^2)).mpr (by nlinarith)⟩

theorem smooth_contraction (hh : 0 < h) (x : Fine n) : ‖action U h x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← parseval (basis U),← parseval (basis U) x]
  apply sum_le_sum
  intro i _
  rw [action_coord,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  obtain ⟨ha,hb⟩ := factor_bounds h hh (show 0 ≤ energy U i from energy_eigen_nonnegative U i)
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

theorem smooth_energy (x : Fine n) :
    RCLike.re ⟪x,action U h x⟫_ℂ =
      ∑ i, factor h (energy U i) * ‖(basis U).repr x i‖^2 := by
  rw [← (basis U).repr.inner_map_map,PiLp.inner_apply,RCLike.re_eq_complex_re,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [RCLike.inner_apply,action_coord,mul_assoc,Complex.mul_conj,
    Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem smooth_coercive (hh : 0 < h) (x : Fine n)
    (hx : ‖low U (h^2) x‖^2 ≤ 1/2 * ‖x‖^2) :
    ‖x‖^2 / 4 ≤ RCLike.re ⟪x,action U h x⟫_ℂ := by
  have ht : ‖x‖^2 / 4 ≤ (‖x‖^2 - ‖low U (h^2) x‖^2)/2 := by linarith
  apply ht.trans
  rw [smooth_energy,← parseval (basis U) x,← parseval (basis U),← sum_sub_distrib,sum_div]
  apply sum_le_sum
  intro i _
  have hi : 0 ≤ energy U i := energy_eigen_nonnegative U i
  rw [low_coord]
  split
  · rw [sub_self,zero_div]
    exact mul_nonneg (factor_bounds h hh hi).1 (sq_nonneg _)
  next hne =>
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    have hg : 1/2 ≤ factor h (energy U i) := by
      rw [factor,le_div_iff₀ (by positivity : 0 < energy U i + h^2)]
      linarith
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg ‖(basis U).repr x i‖)]

#print axioms XuGap.MovingObserver.smooth_star
#print axioms XuGap.MovingObserver.smooth_whole
#print axioms XuGap.MovingObserver.action_eigen
#print axioms XuGap.MovingObserver.action_coord
#print axioms XuGap.MovingObserver.factor_bounds
#print axioms XuGap.MovingObserver.smooth_contraction
#print axioms XuGap.MovingObserver.smooth_energy
#print axioms XuGap.MovingObserver.smooth_coercive

end XuGap.MovingObserver
