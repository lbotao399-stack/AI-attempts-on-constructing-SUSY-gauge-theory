import EbWUnique
import OsForm
import OsQuotient

/-! The infinitesimal scalar condition on two atoms suffices on both finite spans. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {K : Kernel T I} {B : MatrixForm T}

def Relation (B : MatrixForm T) (V : T.L) (f : Test) (v w : T.U.smooth) : Prop :=
  B V f v (T.U.energy 1 w) = B V f (T.U.energy 1 v) w + Complex.I * B V (dt 0 f) v w

theorem atoms (b : Matches E K B) (p : ∀ V, ∃ N m, Bilateral T B V N m)
    (a : AtomicTime E K) (V : T.L) (f : Test) (i j : I) : Relation B V f (E i) (E j) := by
  obtain ⟨d,h,g⟩ := a
  obtain ⟨N,m,e⟩ := p V
  have c := (bra_limit e (h j) f 0 (read E (atom i))).sub
    (ket_limit e (h i) f 0 (read E (atom j)))
  have y : Tendsto (fun n =>
      B V f (read E (atom i)) (read E (d j n)) - B V f (read E (d i n)) (read E (atom j)))
      atTop (𝓝 (B V f (read E (atom i)) (T.U.energy 1 (E j)) -
        B V f (T.U.energy 1 (E i)) (read E (atom j)))) := c
  unfold Matches at b
  simp only [b] at y
  have z := tendsto_nhds_unique y (g V f i j)
  have l := b V (dt 0 f) (atom i) (atom j)
  rw [on_atoms,read_atom,read_atom] at l
  rw [read_atom,read_atom,← l] at z
  unfold Relation
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp z

theorem on_span (V : T.L) (f : Test) (r : ∀ i j, Relation B V f (E i) (E j)) (x y : I →₀ ℂ) :
    Relation B V f (read E x) (read E y) := by
  refine generate (P := fun z => Relation B V f (read E z) (read E y)) ?_ ?_ ?_ ?_ x
  · simp [Relation]
  · intro u v a b
    unfold Relation at *
    simp only [map_add,LinearMap.add_apply,a,b]
    ring
  · intro c u a
    unfold Relation at *
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,a]
    ring
  · intro i
    rw [read_atom]
    refine generate (P := fun z => Relation B V f (E i) (read E z)) ?_ ?_ ?_ ?_ y
    · simp [Relation]
    · intro u v a b
      unfold Relation at *
      simp only [map_add,a,b]
      ring
    · intro c u a
      unfold Relation at *
      simp only [map_smul,map_smulₛₗ,smul_eq_mul,a]
      ring
    · intro j
      rw [read_atom]
      exact r i j

#print axioms WordEstimate.Relation
#print axioms WordEstimate.atoms
#print axioms WordEstimate.on_span
end WordEstimate
