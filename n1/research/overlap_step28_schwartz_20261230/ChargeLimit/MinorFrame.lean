import ChargeLimit.MinorChange

/-! Use the Euclidean norm of each Grassmann insertion, without an
expansion into the absolute values of all its coordinates. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

abbrev Vector (N : ℕ+) := EuclideanSpace ℂ (Component N)
abbrev Axis (N : ℕ+) := Fin (Fintype.card (Component N))
abbrev Frame (N : ℕ+) := OrthonormalBasis (Axis N) ℂ (Vector N)

def index (N : ℕ+) : Axis N ≃ Component N := (Fintype.equivFin _).symm

def field (N : ℕ+) : Vector N →ₗ[ℂ] Grassmann N where
  toFun x := ExteriorAlgebra.ι ℂ x.ofLp
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

def unit (b : Frame N) : FieldOp N :=
  Matrix.of fun p => (b ((index N).symm p)).ofLp

lemma unit_row (b : Frame N) (p q : Component N) :
    (unit b * star (unit b)) p q =
      ⟪b ((index N).symm q), b ((index N).symm p)⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem unit_orthogonal (b : Frame N) : unit b * star (unit b) = 1 := by
  ext p q : 1
  rw [unit_row,orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]
  simp [eq_comm]

lemma field_of_row (U : FieldOp N) (p : Component N) :
    Paper.subst U (gen p) = field N (WithLp.toLp 2 (U p)) := by
  rw [Paper.subst,gen,ExteriorAlgebra.map_apply_ι,Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  rfl

theorem unit_vector (b : Frame N) (i : Axis N) :
    Paper.subst (unit b) (gen (index N i)) = field N (b i) := by
  rw [field_of_row]
  have h : unit b (index N i) = (b i).ofLp := by
    funext p
    simp [unit]
  rw [h,WithLp.toLp_ofLp]

theorem expansion (b : Frame N) (v : Vector N) :
    field N v = ∑ i, b.repr v i • Paper.subst (unit b) (gen (index N i)) := by
  simp only [unit_vector,← map_smul,← map_sum,b.sum_repr]

end ChargeLimit.Minor
