import PhysicalSector.ColourVolume
import SectorGap.QuarticRow

/-!
# The color tensor in a covariant derivative commutator

Conjugating the product of the three actual color basis matrices
preserves its trace. One row of the adjoint action is then removed by
orthogonality. The resulting identity applies to free polynomials,
with no exchange of their factors.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01 LatticeGap
open SectorGap.LocalOrder.Quartic (rotated orthogonal)
namespace SectorGap.LocalOrder.Jets

def orient (a b c : Fin 3) : ℂ :=
  Matrix.trace (colorBasis a * colorBasis b * colorBasis c) / 2

theorem orientation (u : SU2) (a b c : Fin 3) :
    ∑ i, ∑ j, ∑ k, rotated u i a * rotated u j b * rotated u k c * orient i j k =
      orient a b c := by
  have r (M N : Mat2) :
      fundamental u * M * star (fundamental u) * (fundamental u * N * star (fundamental u)) =
      fundamental u * (M*N) * star (fundamental u) := by
    rw [← mul_assoc,← mul_assoc,mul_assoc (fundamental u * M),fund_unitaryL,mul_one]
    simp only [mul_assoc]
  have e : Matrix.trace ((∑ i, rotated u i a • colorBasis i) *
      (∑ j, rotated u j b • colorBasis j) * (∑ k, rotated u k c • colorBasis k)) =
      Matrix.trace (colorBasis a * colorBasis b * colorBasis c) := by
    unfold rotated
    rw [← adjoint_expand,← adjoint_expand,← adjoint_expand,r,r,Matrix.trace_mul_comm,
      ← mul_assoc,fund_unitaryL,one_mul]
  unfold orient
  rw [← e]
  simp only [Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul,Finset.sum_div,mul_assoc,mul_div_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem orient_turn (u : SU2) (a b c : Fin 3) :
    ∑ i, ∑ j, orient a i j * rotated u i b * rotated u j c =
      ∑ k, rotated u a k * orient k b c := by
  simp_rw [← orientation u _ b c]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l => ∑ i, ∑ j, rotated u a k *
      (rotated u l k * rotated u i b * rotated u j c * orient l i j))]
  have eq (l : Fin 3) :
      ∑ k, ∑ i, ∑ j, rotated u a k *
        (rotated u l k * rotated u i b * rotated u j c * orient l i j) =
      (if a = l then (1 : ℂ) else 0) *
        ∑ i, ∑ j, orient l i j * rotated u i b * rotated u j c := by
    rw [← orthogonal u,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.orientation
#print axioms SectorGap.LocalOrder.Jets.orient_turn
