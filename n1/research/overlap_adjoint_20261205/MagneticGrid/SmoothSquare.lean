import EdgeDerivative

/-!
# Quadratic plaquette error for the explicit reference

The two orders of the elementary steps agree through order one.
The estimates hold at every point of the unit cell, including the
boundary, before choosing any lattice size.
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

theorem edge_taylor (ε : ℝ) (i : Fin 4) (s : Set Vec)
    (compact : IsCompact s) (conv : Convex ℝ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      ‖matrixEdge ε i (x,t) - 1 - t • velocity ε x i‖ ≤ C*t^2 := by
  have d (x : Vec) : HasDerivAt (fun t : ℝ => matrixEdge ε i (x,t)) (velocity ε x i) 0 := by
    simpa only [smul_zero,add_zero] using moving_edge ε x 0 i
  simpa only [matrixEdge_zero] using cell_taylor _ (smooth_edge ε i) s compact conv _ d

def pathTwo (ε : ℝ) (i j : Fin 4) (p : Vec × ℝ) : Mat :=
  matrixEdge ε i p * matrixEdge ε j (p.1+p.2 • e i,p.2)

theorem path_smooth (ε : ℝ) (i j : Fin 4) : ContDiff ℝ 2 (pathTwo ε i j) :=
  (smooth_edge ε i).mul ((smooth_edge ε j).comp
    (show ContDiff ℝ 2 (fun p : Vec × ℝ => (p.1+p.2 • e i,p.2)) by fun_prop))

theorem path_derivative (ε : ℝ) (i j : Fin 4) (x : Vec) :
    HasDerivAt (fun t : ℝ => pathTwo ε i j (x,t)) (velocity ε x i + velocity ε x j) 0 := by
  have h : HasDerivAt (fun t : ℝ => matrixEdge ε i (x,t)) (velocity ε x i) 0 := by
    simpa only [smul_zero,add_zero] using moving_edge ε x 0 i
  simpa only [pathTwo,zero_smul,add_zero,matrixEdge_zero,mul_one,one_mul] using
    h.mul (moving_edge ε x (e i) j)

theorem path_zero (ε : ℝ) (i j : Fin 4) (x : Vec) : pathTwo ε i j (x,0) = 1 := by
  simp [pathTwo,matrixEdge_zero]

theorem path_difference (ε : ℝ) (i j : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:Vec) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖pathTwo ε i j (x,t) - pathTwo ε j i (x,t)‖ ≤ C*t^2 := by
  have h := (path_smooth ε i j).sub (path_smooth ε j i)
  have d (x : Vec) : HasDerivAt (fun t : ℝ => pathTwo ε i j (x,t)-pathTwo ε j i (x,t)) 0 0 := by
    simpa only [show velocity ε x i + velocity ε x j - (velocity ε x j + velocity ε x i) = 0
      by abel] using (path_derivative ε i j x).sub (path_derivative ε j i x)
  simpa only [path_zero,sub_self,smul_zero,sub_zero] using cell_taylor _ h (Icc (0:Vec) 1)
    isCompact_Icc (convex_Icc _ _) (fun _ => 0) d

def modelSquare (ε t : ℝ) (x : Vec) (i j : Fin 4) : U :=
  edge ε t x i * edge ε t (x+t • e i) j *
    (edge ε t (x+t • e j) i)⁻¹ * (edge ε t x j)⁻¹

theorem special_norm (u : U) (h : SU u) : ‖(u:Mat)‖ = 1 :=
  ActualU1GaugeAdmissionU01.fund_norm_one (special u h)

theorem square_difference (ε t : ℝ) (x : Vec) (i j : Fin 4) :
    ‖(modelSquare ε t x i j:Mat) - 1‖ ≤
      ‖pathTwo ε i j (x,t) - pathTwo ε j i (x,t)‖ := by
  let a := edge ε t x i * edge ε t (x+t • e i) j
  let b := edge ε t x j * edge ε t (x+t • e j) i
  have h : SU b := SU_mul (edge_SU _ _ _ _) (edge_SU _ _ _ _)
  have eq : modelSquare ε t x i j = a*b⁻¹ := by unfold modelSquare a b; group
  rw [eq,Units.val_mul]
  change ‖(a:Mat) * (↑b⁻¹:Mat) - 1‖ ≤ ‖(a:Mat) - (b:Mat)‖
  have d : ((a:Mat) - (b:Mat)) * (↑b⁻¹:Mat) = (a:Mat) * (↑b⁻¹:Mat) - 1 := by
    rw [sub_mul,show (b:Mat) * (↑b⁻¹:Mat) = 1 from b.val_inv]
  rw [←d]
  exact (norm_mul_le _ _).trans_eq (by rw [special_norm _ (SU_inv h),mul_one])

theorem square_uniform (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, ∀ x ∈ Icc (0:Vec) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖(modelSquare ε t x i j:Mat) - 1‖ ≤ C*t^2 := by
  choose C pos bound using path_difference ε
  let D := ∑ i : Fin 4, ∑ j : Fin 4, C i j
  have le (i j : Fin 4) : C i j ≤ D :=
    (Finset.single_le_sum (f := C i) (fun k _ => (pos i k).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, C l k)
        (fun l _ => Finset.sum_nonneg fun k _ => (pos l k).le) (Finset.mem_univ i))
  refine ⟨D,(pos 0 0).trans_le (le 0 0),?_⟩
  intro i j x hx t ht
  exact (square_difference ε t x i j).trans ((bound i j x hx t ht).trans
    (mul_le_mul_of_nonneg_right (le i j) (sq_nonneg _)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.edge_taylor
#print axioms XuGap.MagneticGrid.path_smooth
#print axioms XuGap.MagneticGrid.path_derivative
#print axioms XuGap.MagneticGrid.path_zero
#print axioms XuGap.MagneticGrid.path_difference
#print axioms XuGap.MagneticGrid.special_norm
#print axioms XuGap.MagneticGrid.square_difference
#print axioms XuGap.MagneticGrid.square_uniform
