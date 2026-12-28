import XuGap.OddBoost
import XuGap.OffsetTransfer

/-!
# Spatial insertion on a continuous translation orbit

Fourier inversion is used only on the compact test. Neither the
translated operator nor its matrix elements need a density in momentum.
-/

noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform InnerProductSpace
namespace XuGap
namespace SpatialInsertion

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4300

variable {h : Spatial → ℂ} {d : Spatial → Momentum}

theorem kernel (f : CompactTransfer) (ch : Continuous h) (hi : Integrable h)
    (cd : Continuous d) (one : ∀ k, f.f k ≠ 0 → (∫ y, h y * offsetPhase (d y) k) = 1)
    (x : Momentum) :
    (∫ y, h y * inverseKernel (f.shift (d y)).test x) = inverseKernel f.test x := by
  let W (k : Momentum) := Complex.exp ((↑(2*π*⟪k,x⟫_ℝ) : ℂ) * Complex.I)
  let Q (y : Spatial) (k : Momentum) :=
    h y * (W k * (offsetPhase (d y) k * f.f k))
  have cq : Continuous (Function.uncurry Q) := by
    have cf : Continuous f.f := f.smooth.continuous
    unfold Function.uncurry Q W offsetPhase
    fun_prop
  have iq : Integrable (Function.uncurry Q) (volume.prod volume) := by
    refine (hi.norm.mul_prod f.test.integrable.norm).mono' cq.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖Q z.1 z.2‖ ≤ ‖h z.1‖ * ‖f.f z.2‖
    simp [Q,W,offsetPhase,norm_mul,Complex.norm_exp]
  have formula (g : CompactTransfer) : inverseKernel g.test x = ∫ k, W k * g.f k := by
    simp only [inverseKernel, SchwartzMap.fourierTransformCLE_symm_apply,
      Real.fourierIntegralInv_eq']
    rfl
  have term (y) : h y * inverseKernel (f.shift (d y)).test x = ∫ k, Q y k := by
    rw [formula, ← integral_const_mul]
    rfl
  simp_rw [term]
  rw [integral_integral_swap iq,formula]
  apply integral_congr_ae
  filter_upwards with k
  have factor (y) : Q y k = (h y * offsetPhase (d y) k) * (W k * f.f k) := by
    unfold Q
    ring
  simp_rw [factor]
  rw [integral_mul_const]
  by_cases hk : f.f k = 0
  · simp [hk]
  · rw [one k hk,one_mul]

theorem translate_integrable {t : Spatial → Momentum} (ct : Continuous t)
    (ch : Continuous h) (hi : Integrable h) {g : Momentum → ℂ}
    (cg : Continuous g) (ig : Integrable g) :
    Integrable (Function.uncurry (fun y x => ‖h y‖ * ‖g (x + t y)‖))
      (volume.prod volume) := by
  let Q (y : Spatial) (x : Momentum) := ‖h y‖ * ‖g (x + t y)‖
  have cq : Continuous (Function.uncurry Q) := by
    unfold Function.uncurry Q
    fun_prop
  have each (y) : (∫ x, Q y x) = ‖h y‖ * ∫ x, ‖g x‖ := by
    unfold Q
    rw [integral_const_mul]
    exact congrArg (fun u => ‖h y‖ * u)
      (integral_add_right_eq_self (fun x => ‖g x‖) (t y))
  have pos (y x) : ‖Q y x‖ = Q y x :=
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change Integrable (Function.uncurry Q) _
  rw [integrable_prod_iff cq.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun y => ?_),?_⟩
  · have hx : Integrable (fun x => ‖g x‖) volume := ig.norm
    exact (hx.comp_add_right (t y)).const_mul ‖h y‖
  · simp only [Function.uncurry_apply_pair,pos,each]
    exact hi.norm.mul_const _

theorem shifted_integrable (f : CompactTransfer) (ch : Continuous h) (hi : Integrable h)
    (cd : Continuous d) :
    Integrable (Function.uncurry (fun y x => ‖h y‖ * ‖inverseKernel (f.shift (d y)).test x‖))
      (volume.prod volume) := by
  simp_rw [f.shift_kernel]
  exact translate_integrable (continuous_const.smul cd) ch hi
    (inverseKernel f.test).continuous (inverseKernel f.test).integrable

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {A : Momentum → F} {M : ℝ}

theorem insert (f : CompactTransfer) (ch : Continuous h) (hi : Integrable h)
    (cd : Continuous d) (one : ∀ k, f.f k ≠ 0 → (∫ y, h y * offsetPhase (d y) k) = 1)
    (ca : Continuous A) (ba : ∀ z, ‖A z‖ ≤ M) :
    offsetRead A 0 f =
      ∫ x, inverseKernel f.test x • ∫ y, h y • A ((-(2*π)) • x + d y) := by
  let Q (y : Spatial) (x : Momentum) :=
    (h y * inverseKernel (f.shift (d y)).test x) • A ((-(2*π)) • x + 0)
  let T (x : Momentum) (y : Spatial) :=
    inverseKernel f.test x • h y • A ((-(2*π)) • x + d y)
  have cf := (inverseKernel f.test).continuous
  have cq : Continuous (Function.uncurry Q) := by
    unfold Function.uncurry Q
    simp_rw [f.shift_kernel]
    fun_prop
  have ct : Continuous (Function.uncurry T) := by
    unfold Function.uncurry T
    fun_prop
  have iq : Integrable (Function.uncurry Q) (volume.prod volume) := by
    refine ((shifted_integrable f ch hi cd).mul_const M).mono' cq.aestronglyMeasurable ?_
    filter_upwards with z
    unfold Function.uncurry Q
    rw [norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left (ba _) (by positivity)
  have it : Integrable (Function.uncurry T) (volume.prod volume) := by
    refine (((inverseKernel f.test).integrable.norm.mul_prod hi.norm).mul_const M).mono'
      ct.aestronglyMeasurable ?_
    filter_upwards with z
    unfold Function.uncurry T
    rw [norm_smul,norm_smul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ba _) (by positivity)
  have left (x) : (∫ y, Q y x) = inverseKernel f.test x • A ((-(2*π)) • x + 0) := by
    unfold Q
    rw [integral_smul_const,kernel f ch hi cd one x]
  have right (x) : (∫ y, T x y) =
      inverseKernel f.test x • ∫ y, h y • A ((-(2*π)) • x + d y) :=
    integral_smul _ _
  unfold offsetRead
  simp_rw [← left,← right]
  rw [← integral_integral_swap iq,integral_integral_swap it]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ x, Q y x) = ∫ x, T x y
  unfold Q T
  simp_rw [mul_smul,smul_comm (inverseKernel f.test _) (h y)]
  rw [integral_smul,integral_smul]
  exact congrArg (fun z => h y • z) (offsetRead_shift A (d y) f).symm

theorem bound (f : CompactTransfer) (ch : Continuous h) (hi : Integrable h)
    (cd : Continuous d) (one : ∀ k, f.f k ≠ 0 → (∫ y, h y * offsetPhase (d y) k) = 1)
    (ca : Continuous A) (ba : ∀ z, ‖A z‖ ≤ M)
    {C : ℝ} (bc : ∀ z, ‖∫ y, h y • A (z + d y)‖ ≤ C) :
    ‖offsetRead A 0 f‖ ≤ (∫ x, ‖inverseKernel f.test x‖) * C := by
  rw [insert f ch hi cd one ca ba,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((inverseKernel f.test).integrable.norm.mul_const C) ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bc _) (norm_nonneg _)

#print axioms XuGap.SpatialInsertion.kernel
#print axioms XuGap.SpatialInsertion.translate_integrable
#print axioms XuGap.SpatialInsertion.shifted_integrable
#print axioms XuGap.SpatialInsertion.insert
#print axioms XuGap.SpatialInsertion.bound
end SpatialInsertion
end XuGap
