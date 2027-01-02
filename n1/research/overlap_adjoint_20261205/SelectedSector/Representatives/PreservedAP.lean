import SelectedSector.ExactInsertion

/-! The original AP expectation is unchanged for every word, for the
exact mean subtraction and for any prescribed common scalar. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag LatticeGap.Xi GoT
open ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {R S : Renormalization tr} {n : ℕ} [NeZero n]

theorem LowReplacement.mean (h : LowReplacement R S) (i N : ℕ) (V : Label)
    (f : Test) (β m : ℝ) :
    LatticeGap.expect β m (S.smear i N V f) = LatticeGap.expect β m (R.smear i N V f) := by
  rw [← one_mul (LatticeGap.expect β m (R.smear i N V f))]
  exact Exchange.expect_of_null fun U => by rw [one_smul]; exact h.smear i N V f U

theorem LowReplacement.field (h : LowReplacement R S) (i N : ℕ) (V : Label)
    (f : Test) (U : Config (tr.size i N)) :
    S.field i N V f U - R.field i N V f U ∈ Exchange.null (tr.size i N) := by
  rw [Renormalization.field,Renormalization.field,h.mean,sub_sub_sub_cancel_right]
  exact h.smear i N V f U

theorem LowReplacement.corrA (h : LowReplacement R S) (i N : ℕ) (w : LatticeGap.Xi.Word Label) :
    LatticeGap.Xi.corrA S i N w = LatticeGap.Xi.corrA R i N w := by
  unfold LatticeGap.Xi.corrA
  refine Eq.trans ?_ (one_mul _)
  apply Exchange.expect_of_null
  intro U
  rw [one_smul]
  apply null_product
  exact fun y => h.field i N y.1 y.2 U

theorem LowReplacement.corr (h : LowReplacement R S) (i N : ℕ) {k : ℕ}
    (V : Fin k → Label) (f : Fin k → Test) :
    S.corr i N V f = R.corr i N V f := by
  have e := h.corrA i N (List.ofFn fun j => (V j,f j))
  simpa only [LatticeGap.Xi.corrA,Renormalization.corr,List.map_ofFn,
    Function.comp_def] using e

theorem LowReplacement.word (h : LowReplacement R S) (i N : ℕ)
    (z : Label → Test → ℂ) (w : LatticeGap.Xi.Word Label) (β m : ℝ) :
    LatticeGap.expect β m (fun U => (w.map fun p =>
      S.smear i N p.1 p.2 U - algebraMap ℂ _ (z p.1 p.2)).prod) =
    LatticeGap.expect β m (fun U => (w.map fun p =>
      R.smear i N p.1 p.2 U - algebraMap ℂ _ (z p.1 p.2)).prod) := by
  refine Eq.trans ?_ (one_mul _)
  apply Exchange.expect_of_null
  intro U
  rw [one_smul]
  apply null_product
  intro y
  rw [sub_sub_sub_cancel_right]
  exact h.smear i N y.1 y.2 U

#print axioms XuGap.SelectedSector.LowReplacement.mean
#print axioms XuGap.SelectedSector.LowReplacement.field
#print axioms XuGap.SelectedSector.LowReplacement.corrA
#print axioms XuGap.SelectedSector.LowReplacement.corr
#print axioms XuGap.SelectedSector.LowReplacement.word
end XuGap.SelectedSector
