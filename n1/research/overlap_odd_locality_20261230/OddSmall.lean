import OddBound
import OddVac
import OddFar

/-!
# Simultaneously small translated tests in any prescribed energy norm
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open VacuumBalance CurrentBalance Set GoT.Deriv

def Small (T : Theory) (v : T.U.smooth) : Prop :=
  ∀ V : T.L, T.par V = -V → ∀ f : Test, HasCompactSupport f →
    ∀ u : E4, Direction u → ∀ U : Set E4, Beyond u U →
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ g ∈ mix f U, p T k (T.field V g v) < ε

def read (T : Theory) (V : T.L) (k : ℕ) : Test →ₗ[ℝ] T.H :=
  (T.U.smooth.subtype ∘ₗ T.U.energy k ∘ₗ (LinearMap.applyₗ T.Ω) ∘ₗ T.field V).restrictScalars ℝ

theorem read_eq (ht : Invariant T) (d : Data T) (V : T.L) (k : ℕ) (f : Test) (x : E4) :
    read T V k (tr x f) = T.U.trans x (read T V k f) := by
  change (T.U.energy k (T.field V (tr x f) T.Ω) : T.H) = _
  rw [fixed_translate d, show T.U.move (-x) T.Ω = T.Ω from Subtype.ext (ht (-x)),
    Point.move_energy]
  rfl

theorem initial (s : Seed T) (d : Data T) (ht : Invariant T) (hu : UniqueLine T) :
    Small T T.Ω := by
  intro V q f _ u _ U b k ε e
  let L := read T V k
  obtain ⟨z,hz,h⟩ := average T (L f) U ⟨u,b⟩ (no_fixed s ht hu V q f k) e
  have i : z ∈ L '' mix f U := by
    rw [mix, L.image_convexHull, Set.image_image]
    simpa only [L,read_eq ht d] using hz
  obtain ⟨g,hg,rfl⟩ := i
  exact ⟨g,hg,h⟩

#print axioms OddLocal.Small
#print axioms OddLocal.read
#print axioms OddLocal.read_eq
#print axioms OddLocal.initial
end OddLocal
