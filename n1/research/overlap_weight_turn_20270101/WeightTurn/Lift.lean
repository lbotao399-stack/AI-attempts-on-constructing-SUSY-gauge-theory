import WeightTurn.Graded

/-! A single filtered lift of the classical quotient. Inversion covariance follows from exact weight and charge, with no restriction on the number of spinors. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

structure Lift (J : Label →ₗ[ℂ] Raw) : Prop where
  rep : ∀ V, classicalZero.mkQ (J V) = V.val
  filtered : ∀ n, ∀ V ∈ Label.dim n, J V ∈ polyDim n
  split : ∀ d V, piece d (J V) = J (part d V)
  reflection : ∀ a V, J (lrefl a V) = Symmetry.refl a (J V)
  phase : ∀ V, J (lQuarter V) = rawQuarter (J V)

theorem exists_lift : ∃ J, Lift J := by
  obtain ⟨J,h,r,p⟩ := equivariant
  refine ⟨diagonal J,h.rep,fun _ _ v => h.filtered v,diagonal_piece J,?_,?_⟩
  · intro a V
    obtain ⟨n,u⟩ := exists_dim V
    rw [diagonal_apply J (lrefl_dim a u),diagonal_apply J u]
    simp only [reflection_part,r,reflect,map_sum]
  · intro V
    obtain ⟨n,u⟩ := exists_dim V
    rw [diagonal_apply J (lQuarter_dim n _ u),diagonal_apply J u]
    simp only [phase_part,p,axial,map_sum]

variable {J : Label →ₗ[ℂ] Raw}

theorem Lift.faithful (h : Lift J) : Injective J := by
  intro V W e
  exact Subtype.ext ((h.rep V).symm.trans ((congrArg classicalZero.mkQ e).trans (h.rep W)))

theorem Lift.parity (h : Lift J) (V : Label) : J (lpar V) = par (J V) := by
  rw [← LatticeCharacter.square,h.phase,h.phase,raw_square]

theorem Lift.inverse (h : Lift J) (V : Label) :
    J (liftAll V) = inversion (J V) := by
  obtain ⟨n,p⟩ := exists_dim V
  rw [← parts p]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [grade_label,map_smul,h.phase,← h.split,grade]

end WeightTurn

#print axioms WeightTurn.exists_lift
#print axioms WeightTurn.Lift.faithful
#print axioms WeightTurn.Lift.parity
#print axioms WeightTurn.Lift.inverse
