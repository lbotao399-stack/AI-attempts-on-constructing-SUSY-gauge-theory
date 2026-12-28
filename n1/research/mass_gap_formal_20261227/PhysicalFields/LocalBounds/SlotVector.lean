import LocalBounds.SpinSlotAction
/-! In the contraction of J with a covector, the Pauli coefficient
of J i j is P j i / 2. The field action therefore uses h transpose. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

def Compose.columnCurrent (M : PointMultiplet q.physical V τ) (P : Mat2) :=
  ((P 0 0 / 2) • M.J 0 0 + (P 1 0 / 2) • M.J 0 1) +
  ((P 0 1 / 2) • M.J 1 0 + (P 1 1 / 2) • M.J 1 1)

theorem Compose.current_matrix (M : PointMultiplet q.physical V τ) (w : Spacetime) :
    vectorCurrent M w = columnCurrent M (pauli w) := rfl

theorem Compose.slot_vector
    (vector : ∀ h i j, A h (M.J i j) =
      D1.mix (matrixColumn h i) (D1.jz M (bar (matrixColumn h j))))
    (h : SL2) (w : Spacetime) :
    A (spinTranspose h) (vectorCurrent M w) = vectorCurrent M (spinTest h w) := by
  rw [current_matrix,current_matrix,pauli_test]
  generalize pauli w = P
  have col (i : Fin 2) : matrixColumn (spinTranspose h) i =
      ((h:Mat2) i 0,(h:Mat2) i 1) := rfl
  simp only [columnCurrent,map_add,map_smul,vector,D1.mix,D1.jz,bar,col,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def]
  match_scalars <;> ring

def Compose.dottedImage (h : SL2) (z : Z) : Z := pullSpinor (spinTranspose h) z

theorem Compose.dotted_first (r : SU2) :
    dottedImage r.val (1,0) = bar (spinColumn r 0) := by
  simp [dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,bar,spinColumn]

theorem Compose.slot_quartic
    (base : B (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ h z, A h (B (fourDotted z)) = B (fourDotted (dottedImage h z)))
    (r : SU2) :
    restrictSpin A r M.Bstar = B (fourDotted (bar (spinColumn r 0))) := by
  change A r.val M.Bstar = _
  rw [←base,quartic,dotted_first]

#print axioms XuGap.Compose.current_matrix
#print axioms XuGap.Compose.slot_vector
#print axioms XuGap.Compose.dotted_first
#print axioms XuGap.Compose.slot_quartic
end XuGap
