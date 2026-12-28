import XuGap.SlotColumn
import XuGap.ShellCasimir

/-!
# A selected column is a pure dotted tensor

All four selection conditions are checked before transporting the copy.
An unselected column contributes the zero intertwiner.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)
variable {m n r : ℕ}

def isDottedColumn (P : PointParity R) (A : Module.End ℂ V)
    (r : ℕ) (K : BiSpin 0 r →ₗ[ℂ] V) : Prop :=
  PureDotted R K ∧ (∀ x, P.sign (K x) = -K x) ∧
    ∀ x, A (K x) = spinCasimir r • K x

theorem slotColumn_law (E : BiSpin m n →ₗ[ℂ] V) (o : Bool) (A : Module.End ℂ V)
    (ht : ∀ g u d, R.act g (E (spinPairPower _ _ u d)) =
      E (spinPairPower _ _ (B.matrix g u) (dottedMap (B.matrix g) d)))
    (hp : ∀ x, P.sign (E x) = if o then -E x else E x)
    (ha : ∀ x, A (E x) = spinCasimir n • E x)
    (j : Fin (m+1) × Fin (n+1)) (i : Fin (r+1)) :
    isDottedColumn P A r (slotColumn E o j r i) := by
  unfold slotColumn
  split
  next h =>
    obtain ⟨rfl,rfl,rfl,_⟩ := h
    change isDottedColumn P A _ E
    refine ⟨?_,?_,ha⟩
    · intro g d
      simpa only [spinPair_dotted] using ht g 0 d
    intro x
    simpa using hp x
  next => simp [isDottedColumn,PureDotted]

def TensorBasis.column (B₀ : TensorBasis V) (n : ℕ) (i : Fin (n+1)) :
    V →ₗ[ℂ] BiSpin 0 n →ₗ[ℂ] V :=
  B₀.basis.constr ℂ fun j => slotColumn (B₀.inject j.1) (B₀.L.odd j.1) j.2 n i

theorem TensorBasis.column_basis (B₀ : TensorBasis V) (n : ℕ) (i : Fin (n+1))
    (j : B₀.L.indices) : B₀.column n i (B₀.basis j) =
      slotColumn (B₀.inject j.1) (B₀.L.odd j.1) j.2 n i :=
  Basis.constr_basis _ _ _ _

include D in
theorem TensorLaw.column_basis (n : ℕ) (i : Fin (n+1)) (j : B₀.L.indices) :
    isDottedColumn P B₀.rightSquare n (B₀.column n i (B₀.basis j)) := by
  rw [B₀.column_basis]
  exact slotColumn_law _ _ _ (fun g => D.turn g j.1) (D.grade _)
    (B₀.central_read (fun k => spinCasimir (B₀.L.dotted k)) _) _ _

#print axioms XuGap.slotColumn_law
#print axioms XuGap.TensorBasis.column_basis
#print axioms XuGap.TensorLaw.column_basis

end XuGap
