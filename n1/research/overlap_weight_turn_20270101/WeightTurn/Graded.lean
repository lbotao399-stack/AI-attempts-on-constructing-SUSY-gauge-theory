import WeightTurn.Assemble
import WeightTurn.AxialSection

/-! The diagonal of a section through gauge invariant polynomials is a section. It intertwines every projection exactly. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

def diagonal (J : Label →ₗ[ℂ] Raw) : Label →ₗ[ℂ] Raw :=
  combine (fun d => (piece d).comp J)

theorem diagonal_apply (J : Label →ₗ[ℂ] Raw) {n : ℕ} {V : Label} (h : V ∈ Label.dim n) :
    diagonal J V = ∑ d ∈ Finset.range (n+1), piece d (J (part d V)) :=
  combine_at _ h

theorem diagonal_part (J : Label →ₗ[ℂ] Raw) (d : ℕ) (V : Label) :
    diagonal J (part d V) = piece d (J (part d V)) :=
  combine_pure _ (homogeneous_part d V)

theorem diagonal_piece (J : Label →ₗ[ℂ] Raw) (d : ℕ) (V : Label) :
    piece d (diagonal J V) = diagonal J (part d V) := by
  obtain ⟨n,h⟩ := exists_dim V
  rw [diagonal_part,diagonal_apply J h,map_sum]
  simp only [piece_piece,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_iff]
  split
  · rfl
  · next e => simp [part_zero h (lt_of_not_ge e)]

theorem Section.rep {J : Label →ₗ[ℂ] Raw} (h : Section J) (V : Label) :
    classicalZero.mkQ (diagonal J V) = V.val := by
  obtain ⟨n,p⟩ := exists_dim V
  rw [diagonal_apply J p,map_sum]
  change _ = labels.subtype V
  conv_rhs => rw [← parts p,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (at_rep i (h _).1).symm.trans (congrArg Subtype.val (homogeneous_part i V))

theorem Section.filtered {J : Label →ₗ[ℂ] Raw} (h : Section J)
    {n : ℕ} {V : Label} (p : V ∈ Label.dim n) : diagonal J V ∈ polyDim n := by
  rw [diagonal_apply J p]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  obtain ⟨_,r⟩ := finite_poly (h (part i V)).2
  exact OneMap.polyDim_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (gauge_dim r _)

end WeightTurn

#print axioms WeightTurn.diagonal_apply
#print axioms WeightTurn.diagonal_part
#print axioms WeightTurn.diagonal_piece
#print axioms WeightTurn.Section.rep
#print axioms WeightTurn.Section.filtered
