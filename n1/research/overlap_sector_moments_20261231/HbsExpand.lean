import HbsClaim

/-!
# Exact matrix reconstruction using a complex basis
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]

def column (F : Sector T) (f : Test) (L : V →ₗ[ℂ] T.L) : V →ₗ[ℂ] F.H :=
  F.U.smooth.subtype ∘ₗ LinearMap.applyₗ F.Ω ∘ₗ LinearMap.applyₗ f ∘ₗ F.field ∘ₗ L

theorem left_sum (F : Sector T) (h : Fin m → Test) (L : V →ₗ[ℂ] T.L)
    (e : Basis ι ℂ V) (x y : V) :
    gram F h (L x) (L y) = ∑ i, conj (e.repr x i) * gram F h (L (e i)) (L y) := by
  change (∑ j, ⟪column F (h j) L x,column F (h j) L y⟫_ℂ) =
    ∑ i, conj (e.repr x i) * ∑ j, ⟪column F (h j) L (e i),column F (h j) L y⟫_ℂ
  conv_lhs => rw [← e.sum_repr x]
  simp only [map_sum,map_smul,sum_inner,inner_smul_left,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem right_sum (F : Sector T) (h : Fin m → Test) (L : V →ₗ[ℂ] T.L)
    (e : Basis ι ℂ V) (x y : V) :
    gram F h (L x) (L y) = ∑ j, e.repr y j * gram F h (L x) (L (e j)) := by
  change (∑ j, ⟪column F (h j) L x,column F (h j) L y⟫_ℂ) =
    ∑ i, e.repr y i * ∑ j, ⟪column F (h j) L x,column F (h j) L (e i)⟫_ℂ
  conv_lhs => rw [← e.sum_repr y]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]

#print axioms SectorMoments.column
#print axioms SectorMoments.left_sum
#print axioms SectorMoments.right_sum
end SectorMoments
