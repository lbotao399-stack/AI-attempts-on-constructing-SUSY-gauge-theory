import SelectedSector.ContactClass
import SelectedSector.PreservedAP

/-! Ordered inside each field. Arbitrary fields of any weight may occur
elsewhere in the word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {R S : Renormalization tr}

theorem LowReplacement.ordered (h : LowReplacement R S) (i N : ℕ)
    (V : Label) (f : Test) (U : Config (tr.size i N)) :
    LatticeDag.Ordered.order (S.smear i N V f U) -
      LatticeDag.Ordered.order (R.smear i N V f U) ∈ Exchange.null (tr.size i N) := by
  rw [← map_sub]
  exact h.on_links i N V f U LatticeDag.Ordered.order
    fun x _ hp hz => ordered_null (tr.a N) U x hp hz

theorem LowReplacement.wordO (h : LowReplacement R S) (i N : ℕ)
    (z : ℕ → ℕ → Label → Test → ℂ) (w : BoundsSplit.Word) :
    LatticeDag.Ordered.wordO S z i N w = LatticeDag.Ordered.wordO R z i N w := by
  unfold LatticeDag.Ordered.wordO
  refine Eq.trans ?_ (one_mul _)
  apply Exchange.expect_of_null
  intro U
  rw [one_smul]
  apply null_product
  intro p
  rw [sub_sub_sub_cancel_right]
  exact h.ordered i N p.1 p.2 U

theorem LowReplacement.bridge {G : Set Label} {z y : ℕ → ℕ → Label → Test → ℂ}
    {R' S' : Renormalization tr} (h : LowReplacement R S) (h' : LowReplacement R' S') :
    ContactIsLower G S z S' y ↔ ContactIsLower G R z R' y := by
  have hv : BoundsSplit.wordVal S z = BoundsSplit.wordVal R z := by
    funext i N w
    exact h.word i N (z i N) w (tr.β i N) (tr.m i N)
  have ho : LatticeDag.Ordered.wordO S' y = LatticeDag.Ordered.wordO R' y := by
    funext i N w
    exact h'.wordO i N y w
  unfold ContactIsLower
  rw [hv,ho]

#print axioms XuGap.SelectedSector.LowReplacement.ordered
#print axioms XuGap.SelectedSector.LowReplacement.wordO
#print axioms XuGap.SelectedSector.LowReplacement.bridge
end XuGap.SelectedSector
