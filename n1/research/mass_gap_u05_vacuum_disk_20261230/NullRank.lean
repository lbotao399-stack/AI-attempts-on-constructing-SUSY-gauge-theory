import SeaDisk.NullModes

/-! The count is the rank deficiency of the original sharp overlap operator in the same antiperiodic box. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}
open XuGap.ActualU1PolaritySpectralU01

theorem rank_sandwich {I : Type} [Fintype I] [DecidableEq I]
    {V : Mat I} (h : star V * V = 1) (T : Mat I) :
    (V * T * star V).rank = T.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have e : star V * (V * T * star V) * V = T := by
    rw [← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,h,mul_one]
  calc
    T.rank = (star V * (V * T * star V) * V).rank := congrArg Matrix.rank e.symm
    _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem normal_rank (U : Config n) :
    (overlap U).rank = (Finset.univ.filter (fun i => ¬eigenSquare U i = 0)).card := by
  classical
  have e : (normalSquare U).rank = (overlap U).rank :=
    Matrix.rank_conjTranspose_mul_self (overlap U)
  let a := (normalPos U).isHermitian
  have t : normalSquare U = spec a.eigenvectorUnitary.val (eigenSquare U) :=
    a.spectral_theorem
  rw [← e,t,spec,rank_sandwich a.eigenvectorUnitary.property.1,Matrix.rank_diagonal,
    Fintype.card_subtype]
  simp only [Ne,Complex.ofReal_eq_zero]

theorem null_rank (U : Config n) :
    nullCount U + (overlap U).rank = slotCount n := by
  rw [nullCount,normal_rank,Finset.filter_card_add_filter_neg_card_eq_card,Finset.card_univ]
  simp [Slot,Site,slotCount,Fintype.card_fun]

#print axioms SeaDisk.rank_sandwich
#print axioms SeaDisk.normal_rank
#print axioms SeaDisk.null_rank

end SeaDisk
end
