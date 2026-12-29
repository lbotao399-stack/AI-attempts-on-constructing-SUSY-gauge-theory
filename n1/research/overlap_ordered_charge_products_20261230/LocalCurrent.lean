import SmoothOperators
import LocalProduct
import FixedGraph

/-!
# A common local alphabet, including smaller current smears

The parity twist acts on labels even for inhomogeneous fields.
The locality input is only a relation on individual generators.
-/
noncomputable section
open Filter GoT
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I}

/-- One fixed field label and a test family varying with the radii. -/
def smear (T : Theory) (V : T.L) (g : I → Test) : Family I T.U.smooth :=
  fun i => T.field V (g i)

def alphabet (T : Theory) (S : Set (I → Test)) : Set (Family I T.U.smooth) :=
  {A | ∃ (V : T.L) (g : I → Test), g ∈ S ∧ A = smear T V g}

theorem alphabet_gen {S : Set (I → Test)} (V : T.L) {g : I → Test} (hg : g ∈ S) :
    Poly (alphabet T S) (smear T V g) :=
  .gen ⟨V,g,hg,rfl⟩

theorem shift_alphabet (h : Rules T) (q : Row) (S : Set (I → Test)) :
    ∀ A ∈ alphabet T S, Push (alphabet T S) (constOp I (charge T q)) A := by
  rintro _ ⟨V,g,hg,rfl⟩
  exact ⟨_,_,alphabet_gen (vary T q V) hg,alphabet_gen (T.par V) hg,
    funext fun i => row_shift h q V (g i)⟩

def Stabilizes (T : Theory) (f : Filter I) (S : Set (I → Test))
    (X : Family I T.U.smooth) : Prop :=
  ∀ (V : T.L) (g : I → Test), g ∈ S → ∀ᶠ i in f,
    X i * T.field V (g i) = T.field (T.par V) (g i) * X i

theorem Stabilizes.slide {S : Set (I → Test)} {X : Family I T.U.smooth}
    (h : Stabilizes T f S X) : ∀ A ∈ alphabet T S, Slides f (alphabet T S) X A := by
  rintro _ ⟨V,g,hg,rfl⟩
  exact ⟨_, alphabet_gen (T.par V) hg, h V g hg⟩

theorem safe_charge {B : I → ℝ} (h : Rules T) (q : Row) (S : Set (I → Test))
    (a : (graph T).Moderate f B (constOp I (charge T q))) :
    Safe (graph T) f B (alphabet T S) T.Ω (constOp I (charge T q)) :=
  ⟨Or.inr ⟨fun _ => row_vacuum h q, shift_alphabet h q S⟩, Or.inr a⟩

#print axioms LocalCharge.smear
#print axioms LocalCharge.alphabet
#print axioms LocalCharge.alphabet_gen
#print axioms LocalCharge.shift_alphabet
#print axioms LocalCharge.Stabilizes
#print axioms LocalCharge.Stabilizes.slide
#print axioms LocalCharge.safe_charge
end LocalCharge
