import SectorGap.JetGrade
import SectorGap.JetOrientation

/-!
# A color cross product in the free polynomial algebra

The left input represents curvature and the right one represents a
fermion. The factors are kept in that order, even before evaluation
on a classical exterior algebra.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open SectorGap.LocalOrder.Quartic (rotated)
namespace SectorGap.LocalOrder.Jets

abbrev Triple := Fin 3 → Raw
def Rotates (P : Triple) : Prop :=
  ∀ (u : SU2) (a : Fin 3), turn u (P a) = ∑ b, rotated u a b • P b

def base (p : Letter) : Triple := fun a => FreeAlgebra.ι ℂ (p,a)

theorem base_rotates (p : Letter) : Rotates (base p) := fun u a => Wick.turned u (p,a)

theorem Rotates.add {P Q : Triple} (h : Rotates P) (k : Rotates Q) : Rotates (P+Q) := by
  intro u a
  simp only [Pi.add_apply,map_add,h u a,k u a,smul_add,Finset.sum_add_distrib]

def bracket (P Q : Triple) : Triple := fun a =>
  ∑ i, ∑ j, orient a i j • (P i * Q j)

theorem rotate_mul {P Q : Triple} (h : Rotates P) (k : Rotates Q)
    (u : SU2) (i j : Fin 3) : turn u (P i * Q j) =
    ∑ b, ∑ c, (rotated u i b * rotated u j c) • (P b * Q c) := by
  rw [map_mul,h u i,k u j,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

private theorem exchange (f : (Fin 3) → (Fin 3) → (Fin 3) → (Fin 3) → Raw) :
    ∑ i, ∑ j, ∑ b, ∑ c, f i j b c = ∑ b, ∑ c, ∑ i, ∑ j, f i j b c := by
  have e := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun ij bc : Fin 3 × Fin 3 => f ij.1 ij.2 bc.1 bc.2)
  simpa only [Fintype.sum_prod_type] using e

private theorem distribute (u : SU2) (a : Fin 3) (P Q : Triple) :
    ∑ k, rotated u a k • bracket P Q k =
      ∑ b, ∑ c, (∑ k, rotated u a k * orient k b c) • (P b * Q c) := by
  unfold bracket
  simp only [Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem Rotates.bracket {P Q : Triple} (h : Rotates P) (k : Rotates Q) :
    Rotates (Jets.bracket P Q) := by
  intro u a
  rw [distribute]
  simp only [Jets.bracket,map_sum,map_smul,rotate_mul h k,Finset.smul_sum,smul_smul,
    ← mul_assoc]
  rw [exchange]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← orient_turn]
  simp only [Finset.sum_smul]

theorem grade_bracket {P Q : Triple} {m n : ℕ}
    (h : ∀ i, P i ∈ grade m) (k : ∀ j, Q j ∈ grade n) (a : Fin 3) :
    bracket P Q a ∈ grade (m+n) := by
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (grade_mul (h i) (k j))

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.rotate_mul
#print axioms SectorGap.LocalOrder.Jets.Rotates.bracket
#print axioms SectorGap.LocalOrder.Jets.grade_bracket
