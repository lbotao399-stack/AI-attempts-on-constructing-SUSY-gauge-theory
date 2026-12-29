import XuGap.Sprint07RegularEnergy
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Use the finite all-four-AP overlap matrix itself. The Hermitian matrix,
eigenvalue indexing and eigenvector columns are those of the original
D01 energy frame (see SOURCES.tsv). No gauge average or gap is assumed.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 LinearMap Matrix
open scoped Matrix InnerProductSpace ComplexOrder

abbrev Fine (n : ℕ) := EuclideanSpace ℂ (Slot n)

variable {n : ℕ} [NeZero n] (U : Config n)

def dirac : Fine n →ₗ[ℂ] Fine n := Matrix.toEuclideanLin (overlap U)

theorem kinetic_positive : ((overlap U)ᴴ * overlap U).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (overlap U)

def basis : OrthonormalBasis (Slot n) ℂ (Fine n) :=
  (kinetic_positive U).1.eigenvectorBasis

def energy : Slot n → ℝ := (kinetic_positive U).1.eigenvalues

theorem native_eigen (i : Slot n) :
    adjoint (dirac U) (dirac U (basis U i)) = (energy U i : ℂ) • basis U i := by
  unfold dirac
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have h := (kinetic_positive U).1.mulVec_eigenvectorBasis i
  apply PiLp.ext
  intro j
  change ((overlap U)ᴴ *ᵥ ((overlap U) *ᵥ ⇑(basis U i))) j = _
  rw [Matrix.mulVec_mulVec]
  change (((overlap U)ᴴ * overlap U) *ᵥ ⇑((kinetic_positive U).1.eigenvectorBasis i)) j = _
  rw [h, Pi.smul_apply, PiLp.smul_apply]
  exact RCLike.real_smul_eq_coe_mul (K := ℂ) _ _

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  (B : Fine n →ₗ[ℂ] Y) (q τ : ℝ)

/-- E = 1_[q,∞)(D†D), in particular including a lower-cutoff atom. -/
def mask := regular (basis U) (energy U) q

/-- The argument y is an output direction, potentially chosen after seeing
the field. This is the actual E B† y, with B in its original units. -/
def observed [FiniteDimensional ℂ Y] (y : Y) : Fine n :=
  mask U q (adjoint B y)

variable [FiniteDimensional ℂ Y]

theorem projected_coefficient (y : Y) (i : Slot n) :
    (basis U).repr (observed U B q y) i =
      if q ≤ energy U i then ⟪B (basis U i), y⟫_ℂ else 0 := by
  unfold observed mask
  rw [regular_coord, OrthonormalBasis.repr_apply_apply, adjoint_inner_right]

/-- Exact same-configuration criterion on the hidden regular space. No
invertibility of BB† or of the weighted high Gram appears in this test. -/
theorem actual_hidden_iff :
    (∀ u, mask U q u = u → B u = 0 → τ * ‖u‖^2 ≤ ‖dirac U u‖^2) ↔
      OptimalRows (basis U) (activeEnergy (energy U) q τ) τ τ (B.comp (mask U q)) :=
  regular_high_iff (basis U) (energy U) q τ B (dirac U) (native_eigen U)

/-- A buffer is free to erase nuisance outputs without observing their
preimages. Its upper endpoint μ is closed, the charged tail is open. -/
theorem actual_buffer (μ : ℝ) (hτ : τ ≤ μ)
    (h : ∀ w, ∃ y,
      Matches (basis U) (activeEnergy (energy U) q τ) τ μ w (observed U B q y) ∧
      mass (basis U) (activeEnergy (energy U) q τ) τ μ (observed U B q y) ≤ ‖w‖^2) :
    ∀ u, mask U q u = u → B u = 0 → τ * ‖u‖^2 ≤ ‖dirac U u‖^2 := by
  apply regular_buffer (basis U) (energy U) q τ B (dirac U) μ hτ (native_eigen U)
  apply buffered_of_rows _ _ _ _ _ hτ
  intro w
  obtain ⟨y, hy⟩ := h w
  refine ⟨y, ?_⟩
  rw [actual_row]
  exact hy

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.Fine
#print axioms XuGap.Sprint07.Actual.dirac
#print axioms XuGap.Sprint07.Actual.kinetic_positive
#print axioms XuGap.Sprint07.Actual.basis
#print axioms XuGap.Sprint07.Actual.energy
#print axioms XuGap.Sprint07.Actual.native_eigen
#print axioms XuGap.Sprint07.Actual.mask
#print axioms XuGap.Sprint07.Actual.observed
#print axioms XuGap.Sprint07.Actual.projected_coefficient
#print axioms XuGap.Sprint07.Actual.actual_hidden_iff
#print axioms XuGap.Sprint07.Actual.actual_buffer
