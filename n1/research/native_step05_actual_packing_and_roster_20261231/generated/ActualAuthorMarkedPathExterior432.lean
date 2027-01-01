import Paper.Target
import OriginalActualPhysicalPathProduct851

/-! Actual physical Paper.Component rectangular source paths, using the
original native path product with its true intermediate occurrence
records. The complete marked exterior bank keeps all external
occurrence labels and maps only the physical Fermion slot bank.
This is a finite exact generated-row composition receiver, not a
producer of the actual fitted path weights/marked-birth estimates. -/
noncomputable section
namespace Paper.ActualAuthorMarkedPathExterior432
open scoped Matrix BigOperators
open XuGap.ActualPhysicalPathProduct851

variable {N M K : ℕ+} {I : Type*}
variable {P : Paper.Component N → Paper.Component M → Type*}
  [∀ i j, Fintype (P i j)]
variable {Q : Paper.Component M → Paper.Component K → Type*}
  [∀ j k, Fintype (Q j k)]

/-- Physical rows are the sum over the actual source path roster. -/
def physicalPathLinear (a : ∀ i j, P i j → ℂ) :
    (Paper.Component M → ℂ) →ₗ[ℂ] (Paper.Component N → ℂ) where
  toFun v := actualPathMatrix a *ᵥ v
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _

/-- Every ODD external labelled generator survives the transfer.
Even square-zero labels are kept as a separate subset coefficient bank below. -/
abbrev MarkedSlots (I : Type*) (N : ℕ+) :=
  (I → ℂ) × (Paper.Component N → ℂ)

def markedPathLinear (I : Type*) (a : ∀ i j, P i j → ℂ) :
    MarkedSlots I M →ₗ[ℂ] MarkedSlots I N where
  toFun v := (v.1, physicalPathLinear a v.2)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro c x; ext <;> simp

abbrev MarkedExterior (I : Type*) (N : ℕ+) :=
  ExteriorAlgebra ℂ (MarkedSlots I N)

def markedPathExterior (I : Type*) (a : ∀ i j, P i j → ℂ) :
    MarkedExterior I M →ₐ[ℂ] MarkedExterior I N :=
  ExteriorAlgebra.map (markedPathLinear I a)

theorem actual_marked_path_linear_comp
    (a : ∀ i j, P i j → ℂ) (b : ∀ j k, Q j k → ℂ) :
    (markedPathLinear I a).comp (markedPathLinear I b) =
      markedPathLinear I (productPathCoeff a b) := by
  apply LinearMap.ext
  intro v
  change (v.1,actualPathMatrix a *ᵥ actualPathMatrix b *ᵥ v.2) =
    (v.1,actualPathMatrix (productPathCoeff a b) *ᵥ v.2)
  rw [actualPathProductMatrix,Matrix.mulVec_mulVec]

/-- Exact two-stage composition on the COMPLETE marked coefficient
algebra, not just empty bra or a fixed field read. The product path
roster is Σ intermediate physical slot, both true path labels. -/
theorem actual_marked_path_exterior_comp
    (a : ∀ i j, P i j → ℂ) (b : ∀ j k, Q j k → ℂ) :
    (markedPathExterior I a).comp (markedPathExterior I b) =
      markedPathExterior I (productPathCoeff a b) := by
  unfold markedPathExterior
  rw [ExteriorAlgebra.map_comp_map,actual_marked_path_linear_comp]

/-- External occurrence-distinct markers stay at their exact coefficient
position, including odd markers when all ordered products are mapped. -/
theorem actual_external_marker_preserved
    (a : ∀ i j, P i j → ℂ) (z : I → ℂ) :
    markedPathExterior I a (ExteriorAlgebra.ι ℂ ((z,0) : MarkedSlots I M)) =
      ExteriorAlgebra.ι ℂ ((z,0) : MarkedSlots I N) := by
  rw [markedPathExterior,ExteriorAlgebra.map_apply_ι]
  congr
  change (z,physicalPathLinear a 0)=(z,0)
  rw [map_zero]

/-- Exact physical gluino generator transfer, as an actual row-path
coefficient, without assuming it is an orthonormal basis map. -/
theorem actual_physical_marker_transfer
    (a : ∀ i j, P i j → ℂ) (x : Paper.Component M → ℂ) :
    markedPathExterior I a (ExteriorAlgebra.ι ℂ ((0,x) : MarkedSlots I M)) =
      ExteriorAlgebra.ι ℂ ((0,actualPathMatrix a *ᵥ x) : MarkedSlots I N) := by
  rw [markedPathExterior,ExteriorAlgebra.map_apply_ι]
  rfl

/-- Even source labels are commuting square-zero variables, not odd
exterior generators. Represent their exact finite polynomial by its
subset-indexed coefficients in the odd/physical exterior bank. -/
abbrev FullMarkedCoefficients (E I : Type*) (N : ℕ+) :=
  Finset E → MarkedExterior I N

def evenLabelProduct {E : Type*} [DecidableEq E]
    (f g : FullMarkedCoefficients E I N) : FullMarkedCoefficients E I N :=
  fun S => ∑ A ∈ S.powerset, f A * g (S \ A)

def fullMarkedPath (E I : Type*) (a : ∀ i j, P i j → ℂ)
    (f : FullMarkedCoefficients E I M) : FullMarkedCoefficients E I N :=
  fun S => markedPathExterior I a (f S)

/-- True even subset convolution, with original order of its odd
and physical coefficient products, commutes with actual row transfer. -/
theorem actual_full_marked_path_product {E : Type*} [DecidableEq E]
    (a : ∀ i j, P i j → ℂ) (f g : FullMarkedCoefficients E I M) :
    fullMarkedPath E I a (evenLabelProduct f g) =
      evenLabelProduct (fullMarkedPath E I a f) (fullMarkedPath E I a g) := by
  funext S
  simp only [fullMarkedPath,evenLabelProduct,map_sum,map_mul]

theorem actual_full_marked_path_comp (E : Type*)
    (a : ∀ i j, P i j → ℂ) (b : ∀ j k, Q j k → ℂ)
    (f : FullMarkedCoefficients E I K) :
    fullMarkedPath E I a (fullMarkedPath E I b f) =
      fullMarkedPath E I (productPathCoeff a b) f := by
  funext S
  have h := DFunLike.congr_fun
    (actual_marked_path_exterior_comp (I:=I) a b) (f S)
  exact h

#print axioms actual_full_marked_path_product
#print axioms actual_full_marked_path_comp
#print axioms actual_marked_path_exterior_comp
#print axioms actual_external_marker_preserved
#print axioms actual_physical_marker_transfer
end Paper.ActualAuthorMarkedPathExterior432
