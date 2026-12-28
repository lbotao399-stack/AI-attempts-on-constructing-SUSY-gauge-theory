import XuGap.CollisionList
import XuGap.PhysicalDescent
import XuGap.DirectionRead
import XuGap.TensorBasis

/-!
# A common finite list for all the polarized collision inputs

The generators are independent of the direction and of the cutoff.
The scalar, current descendants, mixed charges, translations and
quartic tensor slots are taken from the original field multiplet.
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
variable {Y : SpecialTensor R} {s : V} {W : Submodule ℂ V}

abbrev CollisionLabel := Unit ⊕ (Fin 2 × Fin 2 × Fin 2) ⊕
  (Fin 2 × Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 1 × Fin 5)

def SpecialTensor.collisionLabel (Y : SpecialTensor R) (s : V) : CollisionLabel → V
  | .inl _ => s
  | .inr (.inl (i,j,k)) => F.bar i (F.J j k)
  | .inr (.inr (.inl (i,j,k,l))) => F.Q i (F.bar j (F.J k l))
  | .inr (.inr (.inr (.inl (i,j,k,l)))) => F.deriv i j (F.J k l)
  | .inr (.inr (.inr (.inr i))) => Y.table (Pi.basisFun ℂ _ i)

def CollisionSpace (Y : SpecialTensor R) (s : V) (W : Submodule ℂ V) : Prop :=
  ∀ i, Y.collisionLabel s i ∈ W

theorem CollisionSpace.scalar (h : CollisionSpace Y s W) : s ∈ W := h (.inl ())

theorem CollisionSpace.descendant (h : CollisionSpace Y s W) (i j k : Fin 2) :
    F.bar i (F.J j k) ∈ W := h (.inr (.inl (i,j,k)))

theorem CollisionSpace.charge (h : CollisionSpace Y s W) (i j k l : Fin 2) :
    F.Q i (F.bar j (F.J k l)) ∈ W := h (.inr (.inr (.inl (i,j,k,l))))

theorem CollisionSpace.derivative (h : CollisionSpace Y s W) (i j k l : Fin 2) :
    F.deriv i j (F.J k l) ∈ W := h (.inr (.inr (.inr (.inl (i,j,k,l)))))

theorem CollisionSpace.table (h : CollisionSpace Y s W) (x : SpinSlots 1 5) : Y.table x ∈ W := by
  rw [← (Pi.basisFun ℂ (Fin 1 × Fin 5)).sum_repr x,map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  exact W.smul_mem _ (h (.inr (.inr (.inr (.inr i)))))

#print axioms XuGap.CollisionSpace.scalar
#print axioms XuGap.CollisionSpace.descendant
#print axioms XuGap.CollisionSpace.charge
#print axioms XuGap.CollisionSpace.derivative
#print axioms XuGap.CollisionSpace.table

end XuGap
