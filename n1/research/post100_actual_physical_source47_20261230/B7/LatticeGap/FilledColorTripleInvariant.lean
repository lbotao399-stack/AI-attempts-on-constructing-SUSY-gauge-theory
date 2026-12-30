import LatticeGap.FilledAdjointOrientation
import LatticeGap.FilledWeightFiveMixed
/-! Fixed actual epsilon color contraction on arbitrary ordered Raw
generators. The orientation is the literal Pauli conjugation identity,
not an imposed determinant sign. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01
namespace LatticeGap.FilledAdjointOrientation

abbrev Triple := Fin 3 × Fin 3 × Fin 3

def triple (A B C : Fin 3 → Raw) : Raw :=
  ∑ p : Triple, eps p.1 p.2.1 p.2.2 • (A p.1 * B p.2.1 * C p.2.2)

theorem triple_invariant (u : SU2) (A B C : Fin 3 → Raw)
    (hA : ∀ c, turn u (A c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • A b)
    (hB : ∀ c, turn u (B c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • B b)
    (hC : ∀ c, turn u (C c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • C b) :
    turn u (triple A B C) = triple A B C := by
  unfold triple
  simp only [map_sum,map_smul,map_mul,hA,hB,hC]
  have expand (p : Triple) :
      (∑ i : Fin 3,(adjColor u p.1 i : ℂ) • A i) *
      (∑ j : Fin 3,(adjColor u p.2.1 j : ℂ) • B j) *
      (∑ k : Fin 3,(adjColor u p.2.2 k : ℂ) • C k) =
      ∑ q : Triple, ((adjColor u p.1 q.1 : ℂ) *
        (adjColor u p.2.1 q.2.1 : ℂ)*(adjColor u p.2.2 q.2.2 : ℂ)) •
        (A q.1 * B q.2.1 * C q.2.2) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ring
  simp only [expand,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_smul]
  congr 1
  simp only [Fintype.sum_prod_type]
  simpa [mul_assoc] using (adjoint_eps u q.1 q.2.1 q.2.2)

theorem triple_explicit (A B C : Fin 3 → Raw) :
    triple A B C =
      A 0 * B 1 * C 2 + A 1 * B 2 * C 0 + A 2 * B 0 * C 1 -
      A 0 * B 2 * C 1 - A 1 * B 0 * C 2 - A 2 * B 1 * C 0 := by
  simp [triple, Fintype.sum_prod_type,Fin.sum_univ_three,eps]
  abel

#print axioms triple_invariant
#print axioms triple_explicit
end LatticeGap.FilledAdjointOrientation
end
