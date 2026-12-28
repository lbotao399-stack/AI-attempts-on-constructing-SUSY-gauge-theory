import SpatialBoxRead

/-!
# Pullback of the box to physical coordinates

The change of orthonormal basis acts on the integration coordinates
only. In particular it need not be implemented on the state space.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
namespace SpatialInsertion

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 4300

theorem choose_axes {n : Spatial} (hn : ‖n‖ = 1) :
    ∃ T : Spatial ≃ₗᵢ[ℝ] Spatial, T (EuclideanSpace.single 2 1) = n := by
  have h : ‖(EuclideanSpace.single 2 1 : Spatial)‖ = ‖n‖ := by
    rw [hn,EuclideanSpace.norm_single,norm_one]
  exact ⟨_,Submodule.reflection_sub h⟩

def four (t : ℝ) (x : Spatial) : Momentum :=
  coordinates.symm (Fin.cases t (fun i => x i))

theorem four_inner (s t : ℝ) (x y : Spatial) :
    ⟪four s x,four t y⟫_ℝ = t*s + ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  rfl

theorem four_norm (s : ℝ) (x : Spatial) : ‖four s x‖^2 = s^2 + ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,four_inner,real_inner_self_eq_norm_sq,sq s]

theorem split (k : Momentum) : ∃ t x, k = four t x := by
  refine ⟨k 0,(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => k i.succ),?_⟩
  ext i
  cases i using Fin.cases <;> rfl

variable {n : Spatial} (T : Spatial ≃ₗᵢ[ℝ] Spatial) {u r ρ K : ℝ}

def pull (n : Spatial) (u r : ℝ) (y : Spatial) : Momentum :=
  let z := r • T y
  let a := ⟪n,z⟫_ℝ
  four ((u*(0-a)+(0+a)/u)/2) (z + (((0+a)/u-u*(0-a))/2-a) • n)

theorem four_cont : Continuous (fun z : ℝ × Spatial => four z.1 z.2) := by
  apply coordinates.symm.continuous.comp
    (f := fun z : ℝ × Spatial => (Fin.cases z.1 (fun i => z.2 i) : Spacetime))
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ i => exact (EuclideanSpace.proj i : Spatial →L[ℝ] ℝ).continuous.comp continuous_snd

theorem pull_cont (n : Spatial) (u r : ℝ) : Continuous (pull T n u r) := by
  let z (y : Spatial) := r • T y
  let a (y : Spatial) := ⟪n,z y⟫_ℝ
  have cz : Continuous z := continuous_const.smul T.continuous
  have ca : Continuous a := continuous_const.inner cz
  exact four_cont.comp (((continuous_const.mul (continuous_const.sub ca)).add
    ((continuous_const.add ca).div_const _)).div_const _ |>.prodMk
      (cz.add (((((continuous_const.add ca).div_const _).sub
        (continuous_const.mul (continuous_const.sub ca))).div_const _).sub ca |>.smul
          continuous_const)))

theorem adapted_norm (s : ℝ) (p : Spatial) :
    ‖four (r*s) (r • T.symm p)‖ = ‖r • four s p‖ := by
  have h : ‖four (r*s) (r • T.symm p)‖^2 = ‖r • four s p‖^2 := by
    rw [four_norm,norm_smul,norm_smul,T.symm.norm_map,mul_pow,mul_pow,mul_pow,
      four_norm,Real.norm_eq_abs,sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem boost_dot (t : ℝ) (x y : Spatial) :
    ⟪y,boostSpace u (four t x)⟫_ℝ =
      ⟪y,x⟫_ℝ + (((t+x 2)/u-u*(t-x 2))/2-x 2)*y 2 := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_three,Fin.sum_univ_three]
  change x 0 * y 0 + x 1 * y 1 + (((t + x 2)/u-u*(t-x 2))/2)*y 2 =
    x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + _
  ring

theorem pull_phase (axis : T (EuclideanSpace.single 2 1) = n)
    (s : ℝ) (p y : Spatial) :
    offsetPhase (pull T n u r y) (four s p) =
      spatialPhase (boostSpace u (four (r*s) (r • T.symm p))) y := by
  have hz (x : Spatial) : ⟪n,x⟫_ℝ = T.symm x 2 := by
    rw [← axis,T.inner_map_eq_flip,EuclideanSpace.inner_single_left,map_one,one_mul]
  have hy : ⟪n,T y⟫_ℝ = y 2 := by rw [hz,T.symm_apply_apply]
  unfold offsetPhase spatialPhase
  congr 3
  rw [pull,four_inner,boost_dot]
  simp only [real_inner_smul_right,inner_add_right,PiLp.smul_apply,smul_eq_mul,
    hy]
  rw [real_inner_comm n p,hz p,real_inner_comm (T y) p,T.inner_map_eq_flip]
  ring

theorem phase (axis : T (EuclideanSpace.single 2 1) = n) (hr : 0 < r)
    (f : CompactTransfer) (support : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K * (u/r*ρ))
    (k : Momentum) (hk : f.f k ≠ 0) :
    ∃ q : Momentum, ‖q‖ ≤ K * (u*ρ) ∧
      ∀ y, offsetPhase (pull T n u r y) k = spatialPhase (boostSpace u q) y := by
  obtain ⟨s,p,rfl⟩ := split k
  refine ⟨four (r*s) (r • T.symm p),?_,pull_phase T axis s p⟩
  rw [adapted_norm T,norm_smul,Real.norm_of_nonneg hr.le]
  refine (mul_le_mul_of_nonneg_left (support _ hk) hr.le).trans_eq ?_
  field_simp

#print axioms XuGap.SpatialInsertion.choose_axes
#print axioms XuGap.SpatialInsertion.four_inner
#print axioms XuGap.SpatialInsertion.four_norm
#print axioms XuGap.SpatialInsertion.split
#print axioms XuGap.SpatialInsertion.four_cont
#print axioms XuGap.SpatialInsertion.pull_cont
#print axioms XuGap.SpatialInsertion.adapted_norm
#print axioms XuGap.SpatialInsertion.boost_dot
#print axioms XuGap.SpatialInsertion.pull_phase
#print axioms XuGap.SpatialInsertion.phase
end SpatialInsertion
end XuGap
