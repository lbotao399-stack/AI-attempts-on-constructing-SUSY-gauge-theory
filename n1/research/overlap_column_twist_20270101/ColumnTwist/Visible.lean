import ColumnTwist.Difference
import WeightTurn.Visible

/-! A single two-row exterior test detects the correction for every choice of links. Even the free-equation quotient retains its label. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open OrderedIndex LatticeDag.OneMap
namespace ColumnTwist

theorem difference_free :
    ∃ V ∈ Label.dim 6, V ∉ freeNull ∧
      classicalZero.mkQ (tested probeRaw - tested probeReg) = V.val := by
  refine ⟨-LatticeGap.singlet 0 1,Submodule.neg_mem _ (singlet_mem _ _),
    fun h => singlet_not_freeNull (by simpa using Submodule.neg_mem _ h),?_⟩
  rw [difference,map_neg]
  rfl

theorem difference_exterior {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a)
    (U : Config n) (x : Site n) :
    exterior n (polyAt a U x (tested probeRaw)) ≠
      exterior n (polyAt a U x (tested probeReg)) := by
  rw [← sub_ne_zero,← map_sub,← map_sub,difference,map_neg,map_neg,neg_ne_zero]
  intro h
  have e := WeightTurn.two_rows 0 1 a U x
  have z : exterior n (polyAt a U x (singletRaw 0 1)) = 0 := h
  rw [z,map_zero] at e
  have ne : ((a^(-(3:ℝ)/2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ha (-(3:ℝ)/2)).ne'
  exact (smul_ne_zero (mul_ne_zero ne ne) WeightTurn.pair_nz) e.symm

end ColumnTwist

#print axioms ColumnTwist.difference_free
#print axioms ColumnTwist.difference_exterior
