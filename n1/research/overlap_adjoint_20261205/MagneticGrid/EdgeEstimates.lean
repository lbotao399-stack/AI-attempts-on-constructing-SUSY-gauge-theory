import CovariantSeam

/-!
# Uniform consistency and covariant variation on the original forward bonds
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

theorem first_bound (F : Vec × ℝ → Fiber) (h : ContDiff ℝ 1 F) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:Vec) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖F (x,t) - F (x,0)‖ ≤ C*t := by
  let s := Icc (0:Vec) 1 ×ˢ Icc (0:ℝ) 1
  have k : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have c : Convex ℝ s := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C,e⟩ := k.exists_bound_of_continuousOn (h.continuous_fderiv le_rfl).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx t ht
  have a := c.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (h.differentiable le_rfl) y)
    (fun y hy => (e y hy).trans (by linarith [le_abs_self C] : C ≤ |C|+1))
    (show (x,(0:ℝ)) ∈ s from ⟨hx,left_mem_Icc.mpr zero_le_one⟩)
    (show (x,t) ∈ s from ⟨hx,ht⟩)
  have b : ‖(x,t) - (x,(0:ℝ))‖ = t := by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1,ht.1]
  rwa [b] at a

theorem local_error (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v) (i : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:Vec) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖parallel ε v i (x,t) - v x - t • covariant ε v i x‖ ≤ C*t^2 := by
  have c : ContDiff ℝ 2 (parallel ε v i) := smooth_parallel (q:=2) le_rfl ε h i
  simpa only [parallel_zero] using cell_taylor _ c (Icc 0 1)
    isCompact_Icc (convex_Icc _ _) _ (parallel_derivative ε h i)

theorem variation_error (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v) (i j : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:Vec) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖parallel ε (covariant ε v i) j (x,t) - covariant ε v i x‖ ≤ C*t := by
  have c : ContDiff ℝ 1 (parallel ε (covariant ε v i) j) :=
    smooth_parallel (q:=1) (by decide) ε (smooth_covariant ε h i) j
  simpa only [parallel_zero] using first_bound _ c

def forwardAccurate {n : ℕ} [NeZero n] (A : Config n) (V : Site n → Fiber)
    (W : Fin 4 → Site n → Fiber) (C : ℝ) : Prop :=
  ∀ (x : Site n) (j : Fin 4),
    ‖fiberAct (A (x,j)) (V (advance x j)) - V x - (n:ℝ)⁻¹ • W j x‖ ≤ C*(n:ℝ)⁻¹^2 ∧
    ∀ i, ‖fiberAct (A (x,j)) (W i (advance x j)) - W i x‖ ≤ C*(n:ℝ)⁻¹

theorem sampled_forward (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v) (p : periodicColor v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], forwardAccurate (seam (reference ε n))
      (v ∘ vertex) (fun i => covariant ε v i ∘ vertex) C := by
  choose A a u using local_error ε h
  choose B b w using variation_error ε h
  obtain ⟨D,d⟩ := (Set.finite_range A).bddAbove
  obtain ⟨E,f⟩ := (Set.finite_range (fun r : Fin 4 × Fin 4 => B r.1 r.2)).bddAbove
  have l (i : Fin 4) : A i ≤ max D E := (d (mem_range_self i)).trans (le_max_left _ _)
  have r (i j : Fin 4) : B i j ≤ max D E :=
    (show B i j ≤ E from f ⟨(i,j),rfl⟩).trans (le_max_right _ _)
  refine ⟨max D E,(a 0).trans_le (l 0),?_⟩
  intro n _ x j
  constructor
  · simp only [Function.comp_apply,vertex_read ε p]
    exact (u j _ (vertex_range x) _ (mesh_range n)).trans
      (mul_le_mul_of_nonneg_right (l _) (sq_nonneg _))
  · intro i
    simp only [Function.comp_apply,vertex_read ε (covariant_seam ε h p i)]
    exact (w i j _ (vertex_range x) _ (mesh_range n)).trans
      (mul_le_mul_of_nonneg_right (r _ _) (mesh_range n).1)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.first_bound
#print axioms XuGap.MagneticGrid.local_error
#print axioms XuGap.MagneticGrid.variation_error
#print axioms XuGap.MagneticGrid.sampled_forward
