import MassLift.Change

/-! Tied and exactly centered comparisons are equivalent. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
def mean (R : Renormalization tr) : Scalar := fun i N V f =>
  expect (tr.β i N) (tr.m i N) (R.smear i N V f)

theorem tie (R : Renormalization tr) (D : Notes tr) (i N : ℕ) (V : Label) (f : Test) :
    mean R i N V f = tiedScalar R D i N V f + marginal D i N V f :=
  (sub_add_cancel _ _).symm

theorem untie (D : Notes tr) (i N : ℕ) (hv : vac (massless tr) i N ≠ 0) (V : Label) (f : Test) :
    mean D.R i N V f = D.z i N V f + marginal D i N V f := by
  rw [marginal, wordVal_single D.R _ hv, add_sub_cancel]
  rfl

/-- With the bounded one-letter remainder from ScalarConditions the
two uniform comparisons have the very same content. This includes
all positions of lower-dimensional fields in an ordered word. -/
theorem centered_iff (R : Renormalization tr) {D : Notes tr} (hs : ScalarCentred D) :
    MassComparison R (tiedScalar R D) D ↔ MassComparison R (mean R) D.mean := by
  constructor
  · exact change_both (e := marginal D) (w' := mean D.R) (bounded hs)
      (fun i N _ => tie R D i N) (untie D)
  · intro h
    have a : ∀ i N, vac tr i N ≠ 0 → ∀ V f,
        tiedScalar R D i N V f = mean R i N V f + (-marginal D) i N V f := by
      intro i N _ V f
      rw [tie R D i N V f]
      simp only [Pi.neg_apply, add_neg_cancel_right]
    have b : ∀ i N, vac (massless tr) i N ≠ 0 → ∀ V f,
        D.z i N V f = D.mean.z i N V f + (-marginal D) i N V f := by
      intro i N hv V f
      change _ = mean D.R i N V f + _
      rw [untie D i N hv V f]
      simp only [Pi.neg_apply, add_neg_cancel_right]
    exact change_both (D := D.mean) (w' := D.z) (bounded hs).neg a b h

theorem from_labels (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label)
    (f : Fin k → Test) :
    wordVal R (mean R) i N (BoundsSplit.word V f) = R.corr i N V f := by
  unfold wordVal wordObs BoundsSplit.word
  simp only [List.map_ofFn]
  rfl

#print axioms MassLift.mean
#print axioms MassLift.tie
#print axioms MassLift.untie
#print axioms MassLift.centered_iff
#print axioms MassLift.from_labels

end MassLift
end
