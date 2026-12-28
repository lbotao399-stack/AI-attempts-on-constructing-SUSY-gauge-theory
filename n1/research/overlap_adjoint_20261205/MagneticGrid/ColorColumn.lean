import SampledWord

/-!
# The physical spin and color of a charged column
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

def tint (a : Fin 3 → ℂ) : Spin →L[ℂ] Fiber :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => asSite.symm fun j => a j • toSpin v
      map_add' := by
        intro u v
        apply PiLp.ext
        intro j
        change a j • toSpin (u+v) = a j • toSpin u + a j • toSpin v
        rw [map_add,smul_add]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro j
        change a j • toSpin (c • v) = c • a j • toSpin v
        rw [map_smul,smul_comm] }

theorem tint_eval (a : Fin 3 → ℂ) (v : Spin) (j : Fin 3) :
    tint a v j = a j • toSpin v := rfl

theorem tint_inner (a b : Fin 3 → ℂ) (v w : Spin) :
    ⟪tint a v,tint b w⟫_ℂ = (∑ j, star (a j) * b j) * ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [tint_eval,tint_eval,inner_smul_left,inner_smul_right,toSpin.inner_map_map,mul_assoc]
  rfl

def basisMat (a : Fin 3 → ℂ) : Mat := ∑ j, a j • colorBasis j

theorem basis_injective : Function.Injective basisMat := by
  intro a b h
  have e (i j : Fin 2) := congrArg (fun M : Mat => M i j) h
  have p := e 0 1
  have q := e 1 0
  have r := e 0 0
  simp [basisMat,Fin.sum_univ_three,colorBasis] at p q r
  have h0 : a 0 = b 0 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination p/2 + q/2
  funext j
  fin_cases j
  · exact h0
  · rw [h0] at p
    exact add_left_cancel p
  · exact r

theorem color_ext {v w : Fiber} (h : ∀ i, colorField v i = colorField w i) : v = w := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  have k : (fun l => v l i) = (fun l => w l i) := basis_injective (h i)
  exact congrFun k j

theorem tint_matrix (a : Fin 3 → ℂ) (v : Spin) (i : Fin 4) :
    colorField (tint a v) i = (toSpin v i) • basisMat a := by
  simp only [colorField,tint_eval,basisMat,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,
    smul_smul,mul_comm]

def diagonalRead (t : ℝ) : SU2 := special (diagonalU t) (diagonalU_SU t)

theorem diagonal_star (t : ℝ) :
    star (fundamental (diagonalRead t)) = diagonalRotation (-t) := by
  have h := congrArg (fun u : U => ((u⁻¹:U):Mat)) (special_unit _ (diagonalU_SU t))
  exact h

theorem tint_action (a : Fin 3 → ℂ) (v : Spin) (t : ℝ) (c : ℂ)
    (h : diagonalRotation t * basisMat a * diagonalRotation (-t) = c • basisMat a) :
    fiberAct (diagonalRead t) (tint a v) = tint a (c • v) := by
  apply color_ext
  intro i
  rw [color_action,tint_matrix,tint_matrix,map_smul,PiLp.smul_apply,diagonal_star,
    mul_smul_comm,smul_mul_assoc]
  rw [show fundamental (diagonalRead t) = diagonalRotation t from rfl,h,
    smul_comm,smul_smul,smul_eq_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tint_eval
#print axioms XuGap.MagneticGrid.tint_inner
#print axioms XuGap.MagneticGrid.basis_injective
#print axioms XuGap.MagneticGrid.color_ext
#print axioms XuGap.MagneticGrid.tint_matrix
#print axioms XuGap.MagneticGrid.diagonal_star
#print axioms XuGap.MagneticGrid.tint_action
