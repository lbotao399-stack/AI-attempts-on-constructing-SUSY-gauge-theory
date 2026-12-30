import PaperStep12SphereInvariance
import Mathlib.Tactic.FinCases

/-! Explicit real Euclidean 45-degree plane isometry and coordinate
sign flip for the original angular fourth-moment computation. -/
noncomputable section
namespace Paper.Step12SpherePlane
open Paper.Step12SphereMeasure

def H (x:E):E:=WithLp.toLp 2 ![(x 0+x 1)/Real.sqrt 2,(x 0-x 1)/Real.sqrt 2,x 2,x 3]

theorem H0 (x:E):H x 0=(x 0+x 1)/Real.sqrt 2:=rfl
theorem H1 (x:E):H x 1=(x 0-x 1)/Real.sqrt 2:=rfl

def planeIsometry : E≃ₗᵢ[ℝ] E where
  toFun:=H
  invFun:=H
  left_inv x:=by
    ext i
    fin_cases i <;> simp [H]
    all_goals
      have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      have hn:=Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
      field_simp [hn]
      rw [hs]
      ring
  right_inv x:=by
    ext i
    fin_cases i <;> simp [H]
    all_goals
      have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      have hn:=Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
      field_simp [hn]
      rw [hs]
      ring
  map_add' x y:=by
    ext i
    fin_cases i <;> simp [H,add_div,sub_div] <;> ring
  map_smul' r x:=by
    ext i
    fin_cases i <;> simp [H,smul_eq_mul] <;> ring
  norm_map' x:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four]
    change ((x 0+x 1)/Real.sqrt 2)^2+((x 0-x 1)/Real.sqrt 2)^2+
      x 2^2+x 3^2=x 0^2+x 1^2+x 2^2+x 3^2
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring

def Flip (x:E):E:=WithLp.toLp 2 ![-(x 0),x 1,x 2,x 3]

def flipIsometry : E≃ₗᵢ[ℝ] E where
  toFun:=Flip
  invFun:=Flip
  left_inv x:=by ext i; fin_cases i <;> simp [Flip]
  right_inv x:=by ext i; fin_cases i <;> simp [Flip]
  map_add' x y:=by ext i; fin_cases i <;> simp [Flip]; ring
  map_smul' r x:=by ext i; fin_cases i <;> simp [Flip,smul_eq_mul]
  norm_map' x:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four]
    change (-(x 0))^2+x 1^2+x 2^2+x 3^2=x 0^2+x 1^2+x 2^2+x 3^2
    ring

theorem plane_map0 (x:E):planeIsometry x 0=(x 0+x 1)/Real.sqrt 2:=rfl
theorem flip_map0 (x:E):flipIsometry x 0=-(x 0):=rfl
theorem flip_map1 (x:E):flipIsometry x 1=x 1:=rfl

end Paper.Step12SpherePlane
#print axioms Paper.Step12SpherePlane.planeIsometry
#print axioms Paper.Step12SpherePlane.flipIsometry
