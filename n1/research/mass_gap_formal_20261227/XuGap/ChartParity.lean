import XuGap.PhysicalDisplacement
import XuGap.ParityMix

/-!
# Physical parity of a homogeneous multiplet component

Testing the core grading on compact smears does not impose a label
convention for zero components. If the label has the other parity,
all those smears and all point compressions vanish.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {p : Bool} {v w : V}

def MultipletChart.HasParity (C : MultipletChart Z F) (p : Bool) (v : V) : Prop :=
  SingleParity F p v ∧ ∀ f : SpaceTest, HasCompactSupport ⇑f →
    Z.fields.grade.core * C.readTest p f v * Z.fields.grade.core =
      if p then -C.readTest p f v else C.readTest p f v

theorem MultipletChart.parity_iff : C.HasParity p v ↔
    SingleParity F p v ∧ (Z.fields.parity (C.label p v) = p ∨
      ∀ f : SpaceTest, HasCompactSupport ⇑f → C.readTest p f v = 0) := by
  have h (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
      Z.fields.grade.core * C.readTest p f v * Z.fields.grade.core =
        if Z.fields.parity (C.label p v) then -C.readTest p f v else C.readTest p f v := by
    have ht : C.readTest p f v = (Z.fields.smear (C.label p v) f).act := C.sample f hf p v
    rw [ht]
    exact CoreField.grade_twice _ (Z.fields.odd_even _ f)
  constructor
  · intro a
    refine ⟨a.1,or_iff_not_imp_left.mpr fun k f hf => ?_⟩
    have ha := Z.fields.grade.decompose (a.2 f hf) p
    rw [Z.fields.grade.decompose (h f hf) p,if_neg (Ne.symm k),if_pos rfl] at ha
    exact ha.symm
  rintro ⟨a,t⟩
  refine ⟨a,fun f hf => ?_⟩
  rw [h f hf]
  rcases t with t|t
  · rw [t]
  simp [t f hf]

theorem MultipletChart.HasParity.unmatched (a : C.HasParity p v)
    (h : Z.fields.parity (C.label p v) ≠ p) : C.full v = 0 := by
  funext c
  rw [C.single a.1]
  exact (C.weak c p v).unique (OriginCompression.empty _) ((MultipletChart.parity_iff.mp a).2.resolve_left h)

theorem MultipletChart.HasParity.scale (a : C.HasParity p v) (z : ℂ) :
    C.HasParity p (z • v) := by
  refine ⟨a.1.scale z,fun f hf => ?_⟩
  rw [map_smul,mul_smul_comm,smul_mul_assoc,a.2 f hf]
  split <;> simp

theorem MultipletChart.HasParity.add (a : C.HasParity p v) (b : C.HasParity p w) :
    C.HasParity p (v+w) := by
  refine ⟨a.1.add b.1,fun f hf => ?_⟩
  rw [map_add,mul_add,add_mul,a.2 f hf,b.2 f hf]
  split <;> simp [add_comm]

#print axioms XuGap.MultipletChart.parity_iff
#print axioms XuGap.MultipletChart.HasParity.unmatched
#print axioms XuGap.MultipletChart.HasParity.scale
#print axioms XuGap.MultipletChart.HasParity.add

end XuGap
