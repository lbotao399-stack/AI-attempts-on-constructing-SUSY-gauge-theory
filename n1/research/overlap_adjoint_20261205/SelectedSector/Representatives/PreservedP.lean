import SelectedSector.PreservedAP
import LatticeDag.Xi

/-! A single change of the zero-mass prescription. The mean subtracted
on the magnetic cover is still the original AP mean. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag LatticeGap.Xi GoT
open ActualFiniteSU2OverlapU01
variable {P : Programme} (X : Auxiliary P) {S : Renormalization P.tr}

/-- The positive-mass programme is fixed. -/
abbrev changeZero (ht : ¬ P.tr.Massless) (S : Renormalization P.tr) : Auxiliary P :=
  { X with R0 := S, R0_massless := fun hm => (ht hm).elim }

variable (ht : ¬ P.tr.Massless) (h : LowReplacement X.R0 S)
include h

theorem changeZero_AP (i N : ℕ) (w : LatticeGap.Xi.Word Label) :
    LatticeDag.Xi.corr0 (changeZero X ht S) i N w = LatticeDag.Xi.corr0 X i N w := by
  unfold LatticeDag.Xi.corr0
  refine Eq.trans ?_ (one_mul _)
  apply Exchange.expect_of_null
  intro U
  rw [one_smul]
  apply null_product
  intro y
  exact MassLift.centered_equiv (P.tr.β i N) 0 (h.smear i N y.1 y.2) U

theorem changeZero_field (i N : ℕ) (V : Label) (f : Test) (U : Config (X.size N)) :
    (show Obs (X.size N) from (changeZero X ht S).field i N V f U) - X.field i N V f U ∈ Exchange.null (X.size N) := by
  change (Periodic.smear X N (S.ren i N V) f U -
    algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) 0 (S.smear i N V f))) -
    (Periodic.smear X N (X.R0.ren i N V) f U -
    algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) 0 (X.R0.smear i N V f))) ∈ _
  rw [h.mean,sub_sub_sub_cancel_right,Periodic.smear,Periodic.smear,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro y _
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ (h.insert i N V (fun γ => profile γ f (X.pos N y))
    (Magnetic.polyAt (P.tr.a N) U y) LinearMap.id ?_)
  intro Q hQ e
  exact insertion_null _ (fun α j => Periodic.polyAt_par (MassLift.odd_letter α j) _ _ _) hQ e

theorem changeZero_P (i N : ℕ) (w : LatticeGap.Xi.Word Label) :
    (changeZero X ht S).corr i N w = X.corr i N w := by
  unfold Auxiliary.corr
  refine Eq.trans ?_ (one_mul _)
  apply Periodic.expect_of_null
  intro U
  rw [one_smul]
  apply null_product
  exact fun y => changeZero_field X ht h i N y.1 y.2 U

#print axioms XuGap.SelectedSector.changeZero
#print axioms XuGap.SelectedSector.changeZero_AP
#print axioms XuGap.SelectedSector.changeZero_field
#print axioms XuGap.SelectedSector.changeZero_P
end XuGap.SelectedSector
