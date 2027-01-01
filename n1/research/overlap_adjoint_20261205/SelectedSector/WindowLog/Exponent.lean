import WindowLog.Neumann

/-! Center the actual quadratic polynomial before using the inverse series. The linear residual uses the transpose of the unsymmetrized columns. The remaining ordered terms have A at the right endpoint. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}
variable {g : ℝ} {z w j : G → ℝ}

def mean (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ) :=
  -((actualRtilde A O 0)ᵀ *ᵥ j)

def linear (g : ℝ) (A : Matrix G G ℝ) (w j : G → ℝ) := (-g⁻¹) • (A *ᵥ w + j)

def form (A : Matrix G G ℝ) (j w : G → ℝ) := w ⬝ᵥ (A *ᵥ w) / 2 + j ⬝ᵥ w

omit [DecidableEq G] in
theorem symmetric (p : A.IsHermitian) (w z : G → ℝ) :
    w ⬝ᵥ (A *ᵥ z) = (A *ᵥ w) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,← Matrix.conjTranspose_eq_transpose_of_trivial,p.eq]

omit [DecidableEq G] in
theorem centered (p : A.IsHermitian) (hg : 0 < g) (w z j : G → ℝ) :
    -(form A j (w + g • z) - form A j w) / g^2 =
      linear g A w j ⬝ᵥ z - z ⬝ᵥ (A *ᵥ z) / 2 := by
  simp only [form,linear,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,
    add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,symmetric p w z,
    dotProduct_comm z (A *ᵥ w)]
  field_simp
  ring

def quadratic (z : G → ℝ) : Matrix G G ℝ →ₗ[ℝ] ℝ where
  toFun R := z ⬝ᵥ (R *ᵥ z) / 2
  map_add' := by intro X Y; rw [Matrix.add_mulVec,dotProduct_add,add_div]
  map_smul' := by
    intro c X
    simp only [RingHom.id_apply,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_div_assoc]

theorem quadratic_sum (s : ‖A*C-1‖ < 1) (z : G → ℝ) :
    HasSum (fun n : ℕ => z ⬝ᵥ (((-(A*C-1))^(n+1)*A) *ᵥ z) / 2)
      (z ⬝ᵥ ((C⁻¹-A) *ᵥ z) / 2) :=
  (quadratic z).toContinuousLinearMap.hasSum (inverse_correction s)

theorem ratio (p : A.IsHermitian) (s : ‖A*C-1‖ < 1) (hg : 0 < g) (w z j : G → ℝ) :
    -(form A j (w + g • z) - form A j w) / g^2 + z ⬝ᵥ (C⁻¹ *ᵥ z) / 2 =
      linear g A w j ⬝ᵥ z +
        ∑' n : ℕ, z ⬝ᵥ (((-(A*C-1))^(n+1)*A) *ᵥ z) / 2 := by
  rw [centered p hg,(quadratic_sum s z).tsum_eq,Matrix.sub_mulVec,dotProduct_sub]
  ring

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.mean
#print axioms XuGap.WindowLog.linear
#print axioms XuGap.WindowLog.form
#print axioms XuGap.WindowLog.symmetric
#print axioms XuGap.WindowLog.centered
#print axioms XuGap.WindowLog.quadratic
#print axioms XuGap.WindowLog.quadratic_sum
#print axioms XuGap.WindowLog.ratio
