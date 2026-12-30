import SectorGap.Essential
import XuGap.ContinuumSector

/-!
# The four real closures of the H1 supercharges

We work on the literal smooth space of the joint spectrum. The mixed
anticommutator uses lower momenta. Its factor of two is fixed by the
H1 algebra, and the four real squares therefore cost eight times the
Hamiltonian form. All products here are on the common invariant core.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology

namespace SectorGap.Charges

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

def axis (G : Superalgebra D) (i : Fin 2) (z : ℂ) : Module.End ℂ D :=
  z • G.Q i + conj z • G.bar i

def op (G : Superalgebra D) (i : Fin 2) (z : ℂ) : H →ₗ.[ℂ] H :=
  ⟨D, D.subtype.comp (axis G i z)⟩

theorem symmetric (G : Superalgebra D) (i : Fin 2) (z : ℂ) :
    (op G i z).IsFormalAdjoint (op G i z) := by
  intro v w
  change ⟪axis G i z v,w⟫_ℂ = ⟪v,axis G i z w⟫_ℂ
  simp only [axis,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,
    inner_add_right,inner_smul_left,inner_smul_right,starRingEnd_self_apply,G.adj,G.adj_bar]
  rw [add_comm]

def anti (R S : Module.End ℂ D) := R * S + S * R

private theorem add_left (R S B : Module.End ℂ D) :
    anti (R + S) B = anti R B + anti S B := by
  simp only [anti,add_mul,mul_add]
  abel

private theorem add_right (B R S : Module.End ℂ D) :
    anti B (R + S) = anti B R + anti B S := by
  simp only [anti,add_mul,mul_add]
  abel

private theorem scale (R S : Module.End ℂ D) (z w : ℂ) :
    anti (z • R) (w • S) = (z * w) • anti R S := by
  simp only [anti,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add]
  rw [mul_comm w z]

theorem algebra (G : Superalgebra D) (i j : Fin 2) (z w : ℂ) :
    anti (axis G i z) (axis G j w) =
      (z * conj w * 2) • bispinor G.P i j +
      (w * conj z * 2) • bispinor G.P j i := by
  have rev : anti (G.bar i) (G.Q j) = (2 : ℂ) • bispinor G.P j i :=
    (add_comm _ _).trans (G.mixed j i)
  simp only [axis,add_left,add_right,scale,
    show anti (G.Q i) (G.Q j) = 0 from G.qq i j,
    show anti (G.bar i) (G.bar j) = 0 from G.bb i j,
    show anti (G.Q i) (G.bar j) = (2 : ℂ) • bispinor G.P i j from G.mixed i j,
    rev,smul_zero,zero_add,add_zero,smul_smul]
  rw [mul_comm (conj z) w,add_comm]

theorem pair (G : Superalgebra D) (i : Fin 2) (v : D) :
    ‖axis G i 1 v‖^2 + ‖axis G i Complex.I v‖^2 =
      2 * (‖G.Q i v‖^2 + ‖G.bar i v‖^2) := by
  simp only [axis,LinearMap.add_apply,LinearMap.smul_apply,map_one,one_smul,
    Complex.conj_I,neg_smul,← sub_eq_add_neg,← smul_sub,norm_smul,Complex.norm_I,
    one_mul,sq]
  exact parallelogram_law_with_norm ℂ _ _

theorem cost (G : Superalgebra D) (v : D) :
    (∑ i, (‖axis G i 1 v‖^2 + ‖axis G i Complex.I v‖^2)) =
      8 * (⟪v,G.P 0 v⟫_ℂ).re := by
  simp only [pair,← Finset.mul_sum,G.charge_cost]
  ring

variable [CompleteSpace H] {S : JointSpectrum H}
  {L ι : Type} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)

theorem vacuum (i : Fin 2) (z : ℂ) : axis X.fields.susy i z X.fields.vacuum = 0 := by
  simp [axis,(X.vacuum_susy i).1,(X.vacuum_susy i).2]

theorem preserve (i : Fin 2) (z : ℂ) (e : ℝ) (he : 0 ≤ e)
    (v : S.resolution.smooth) (hv : S.cut e v = (v : H)) :
    S.cut e (axis X.fields.susy i z v) = (axis X.fields.susy i z v : H) := by
  obtain ⟨q,b⟩ := X.fields.susy.preserve X.energy he hv i
  simp only [axis,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,map_add,map_smul,q,b]

/-- The self-adjoint operator is the actual Hilbert adjoint. The
unbounded graph is approximated by the same energy projections for
every real direction. -/
theorem essential (i : Fin 2) (z : ℂ) : Essential (op X.fields.susy i z) :=
  Essential.of_exhaustion (symmetric _ i z) (fun n => S.cut n)
    (fun n => (S.cut_band n).hermitian) (fun n => (S.cut_band n).idem)
    (fun n => X.energy.domain n (Nat.cast_nonneg _))
    (fun n => preserve X i z n (Nat.cast_nonneg _)) S.cut_tendsto

/-- A single domain for any real linear combination of the four
components. This does not assume that a sum of arbitrary self-adjoint
extensions on their intersected domains is closed. -/
def blend (G : Superalgebra D) (z : Fin 2 → ℂ) : H →ₗ.[ℂ] H :=
  ⟨D,D.subtype.comp (axis G 0 (z 0) + axis G 1 (z 1))⟩

theorem all_directions (z : Fin 2 → ℂ) : Essential (blend X.fields.susy z) := by
  let G := X.fields.susy
  have add (v : S.resolution.smooth) :
      blend G z v = (axis G 0 (z 0) v : H) + (axis G 1 (z 1) v : H) := rfl
  have sym : (blend G z).IsFormalAdjoint (blend G z) := by
    intro v w
    rw [add,add,inner_add_left,inner_add_right]
    exact congrArg₂ (· + ·) (symmetric G 0 (z 0) v w) (symmetric G 1 (z 1) v w)
  refine Essential.of_exhaustion sym (fun n => S.cut n)
    (fun n => (S.cut_band n).hermitian) (fun n => (S.cut_band n).idem)
    (fun n => X.energy.domain n (Nat.cast_nonneg _)) ?_ S.cut_tendsto
  intro n v hv
  rw [add,map_add]
  exact congrArg₂ (· + ·) (preserve X 0 (z 0) n (Nat.cast_nonneg _) v hv)
    (preserve X 1 (z 1) n (Nat.cast_nonneg _) v hv)

theorem odd (i : Fin 2) (z : ℂ) : axis X.fields.susy i z * X.fields.grade.core =
    -(X.fields.grade.core * axis X.fields.susy i z) := by
  simp only [axis,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    X.fields.oddQ,X.fields.oddBar,smul_neg,neg_add]

end SectorGap.Charges

#print axioms SectorGap.Charges.algebra
#print axioms SectorGap.Charges.cost
#print axioms SectorGap.Charges.vacuum
#print axioms SectorGap.Charges.essential

#print axioms SectorGap.Charges.all_directions
#print axioms SectorGap.Charges.odd
