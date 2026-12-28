import LocalBounds.SpinAction

/-!
# The Hermitian matrices for boosts in an arbitrary spatial direction

First establish the spatial Pauli relation by polarization. The two
parameters a and b are real. The determinant-one and positivity conditions
are separated from the matrix algebra, including the mixed terms.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

def Compose.spatialPauli (x : Spatial) : Mat2 := pauli (merge (0,x))

theorem Compose.spatial_pauli_add (x y : Spatial) :
    spatialPauli (x+y) = spatialPauli x + spatialPauli y := by
  simp only [spatialPauli,← pauli_add,← map_add]
  rw [show ((0,x) : Four) + (0,y) = (0,x+y) by ext <;> simp]

theorem Compose.spatial_pauli_smul (t : ℝ) (x : Spatial) :
    spatialPauli (t • x) = t • spatialPauli x := by
  simp only [spatialPauli,← pauli_smul,← map_smul]
  rw [show t • ((0,x) : Four) = (0,t • x) by ext <;> simp]

theorem Compose.pauli_time : pauli (merge (1,0)) = 1 := by
  have a : merge (1,0) 0 = 1 := rfl
  have b : merge (1,0) 1 = 0 := rfl
  have c : merge (1,0) 2 = 0 := rfl
  have d : merge (1,0) 3 = 0 := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauli,a,b,c,d]

theorem Compose.pauli_four (p : Four) :
    pauli (merge p) = p.1 • (1 : Mat2) + spatialPauli p.2 := by
  rw [spatialPauli,← pauli_time,← pauli_smul,← pauli_add,← map_smul,← map_add]
  have e : p.1 • ((1,0) : Four) + (0,p.2) = p := by ext <;> simp
  rw [e]

theorem Compose.spatial_pauli_square (x : Spatial) :
    spatialPauli x * spatialPauli x = (‖x‖ ^ 2 : ℝ) • (1 : Mat2) := by
  have h : ‖x‖ ^ 2 = merge (0,x) 1 ^ 2 + merge (0,x) 2 ^ 2 + merge (0,x) 3 ^ 2 := by
    simpa only [split_four] using split_spatial_sq (merge (0,x))
  have t : merge (0,x) 0 = 0 := rfl
  rw [h]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spatialPauli,pauli,t,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,sq] <;> ring

theorem Compose.spatial_pauli_pair (x y : Spatial) :
    spatialPauli x * spatialPauli y + spatialPauli y * spatialPauli x =
      (2 * ⟪x,y⟫_ℝ) • (1 : Mat2) := by
  have h := spatial_pauli_square (x+y)
  rw [spatial_pauli_add,norm_add_sq_real] at h
  calc
    _ = (spatialPauli x + spatialPauli y) * (spatialPauli x + spatialPauli y) -
        spatialPauli x * spatialPauli x - spatialPauli y * spatialPauli y := by
          simp only [add_mul,mul_add]
          abel
    _ = _ := by rw [h,spatial_pauli_square,spatial_pauli_square]; module

theorem Compose.spatial_pauli_unit {n : Spatial} (hn : ‖n‖ = 1) :
    spatialPauli n * spatialPauli n = 1 := by
  rw [spatial_pauli_square,hn,one_pow,one_smul]

theorem Compose.spatial_pauli_sandwich {n : Spatial} (hn : ‖n‖ = 1) (x : Spatial) :
    spatialPauli n * spatialPauli x * spatialPauli n =
      (2 * ⟪n,x⟫_ℝ) • spatialPauli n - spatialPauli x := by
  have h := congrArg (fun A : Mat2 => A * spatialPauli n) (spatial_pauli_pair n x)
  dsimp only at h
  rw [add_mul,Matrix.mul_assoc (spatialPauli x),spatial_pauli_unit hn,mul_one,smul_mul_assoc,
    one_mul] at h
  exact eq_sub_of_add_eq h

def Compose.boostMatrix (n : Spatial) (a b : ℝ) : Mat2 := pauli (merge (a,b • n))

theorem Compose.boost_matrix_formula (n : Spatial) (a b : ℝ) :
    boostMatrix n a b = a • (1 : Mat2) + b • spatialPauli n := by
  rw [boostMatrix,pauli_four,spatial_pauli_smul]

theorem Compose.boost_matrix_det {n : Spatial} (hn : ‖n‖ = 1) (a b : ℝ) :
    (boostMatrix n a b).det = ((a^2 - b^2 : ℝ) : ℂ) := by
  rw [boostMatrix,det_split,split_four]
  simp only [norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]

theorem Compose.boost_matrix_mul {n : Spatial} (hn : ‖n‖ = 1) (a b c d : ℝ) :
    boostMatrix n a b * boostMatrix n c d = boostMatrix n (a*c+b*d) (a*d+b*c) := by
  simp only [boost_matrix_formula,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,
    one_mul,mul_one,spatial_pauli_unit hn]
  module

theorem Compose.boost_matrix_spatial {n : Spatial} (hn : ‖n‖ = 1) (x : Spatial)
    (a b : ℝ) (h : a^2 - b^2 = 1) :
    boostMatrix n a b * spatialPauli x * boostMatrix n a b =
      (2*a*b*⟪n,x⟫_ℝ) • (1 : Mat2) + spatialPauli x +
      (2*b^2*⟪n,x⟫_ℝ) • spatialPauli n := by
  calc
    _ = (a^2) • spatialPauli x +
        (a*b) • (spatialPauli n * spatialPauli x + spatialPauli x * spatialPauli n) +
        (b^2) • (spatialPauli n * spatialPauli x * spatialPauli n) := by
          simp only [boost_matrix_formula,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,
            one_mul,mul_one]
          module
    _ = (2*a*b*⟪n,x⟫_ℝ) • (1 : Mat2) + (a^2-b^2) • spatialPauli x +
          (2*b^2*⟪n,x⟫_ℝ) • spatialPauli n := by
          rw [spatial_pauli_pair,spatial_pauli_sandwich hn]
          module
    _ = _ := by rw [h,one_smul]

theorem Compose.boost_matrix_four {n : Spatial} (hn : ‖n‖ = 1) (p : Four)
    (a b : ℝ) (h : a^2 - b^2 = 1) :
    boostMatrix n a b * pauli (merge p) * boostMatrix n a b =
      pauli (merge ((a^2+b^2)*p.1 + 2*a*b*⟪n,p.2⟫_ℝ,
        p.2 + (2*a*b*p.1 + 2*b^2*⟪n,p.2⟫_ℝ) • n)) := by
  rw [pauli_four p,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,
    boost_matrix_mul hn,boost_matrix_spatial hn p.2 a b h,boost_matrix_formula,pauli_four]
  simp only [spatial_pauli_add,spatial_pauli_smul]
  module

#print axioms XuGap.Compose.spatial_pauli_add
#print axioms XuGap.Compose.spatial_pauli_smul
#print axioms XuGap.Compose.pauli_time
#print axioms XuGap.Compose.pauli_four
#print axioms XuGap.Compose.spatial_pauli_square
#print axioms XuGap.Compose.spatial_pauli_pair
#print axioms XuGap.Compose.spatial_pauli_unit
#print axioms XuGap.Compose.spatial_pauli_sandwich
#print axioms XuGap.Compose.boost_matrix_formula
#print axioms XuGap.Compose.boost_matrix_det
#print axioms XuGap.Compose.boost_matrix_mul
#print axioms XuGap.Compose.boost_matrix_spatial
#print axioms XuGap.Compose.boost_matrix_four
end XuGap
