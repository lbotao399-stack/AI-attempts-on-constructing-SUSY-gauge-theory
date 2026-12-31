import BoundaryWords.ContactSpin

/-! Reflection exchanges the left and signed right contractions exactly. All spin sums are retained. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
open LatticeDag XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU2SpinReality

theorem reflected_pair (μ : Fin 4) (i j : Slot n) :
    (∑ x, mirT μ i x * ∑ y, contact x y * mirT μ j y) = -star (contact i j) := by
  have h := contact_conjugate (n:=n) μ
  rw [Matrix.mul_assoc] at h
  exact congrArg (fun M : Op n => M i j) h

theorem mirror_cut (μ : Fin 4) (i : Slot n) (w : List (Slot n)) :
    finalCut (mirT μ i) (mir (mirT μ) (mon w)) =
      mir (mirT μ) (leftCut (contact i) (mon w)) := by
  induction w with
  | nil =>
    rw [mon_nil,mir_one,final_apply,(cut_one _).1,map_zero]
    exact Finset.sum_eq_zero fun x _ => by rw [(cut_one _).2,smul_zero]
  | cons j w ih =>
    rw [mon_cons,mir_mul,mir_ι,final_row,reflected_pair,ih,front_left,map_sub,
      map_smulₛₗ,mir_mul,mir_ι,starRingEnd_apply,neg_smul]
    abel

theorem mirrored_order (μ : Fin 4) (w : List (Slot n)) :
    order (mir (mirT μ) (mon w)) = mir (mirT μ) (order (mon w)) := by
  induction w using orderWord.induct with
  | case1 =>
    have g : order (1 : Obs n) = 1 := by rw [← mon_nil,order_mon,orderWord,mon_nil]
    rw [mon_nil,mir_one,g,mir_one]
  | case2 i l ih he =>
    rw [mon_cons,mir_mul,mir_ι,order_row,ih,mirror_cut,order_left,map_sub,mir_mul,mir_ι]
    congr 1
    rw [front_mon,removeLetter]
    simp only [map_sum,map_smul,map_smulₛₗ,he,RingHom.id_apply]

#print axioms BoundaryWords.reflected_pair
#print axioms BoundaryWords.mirror_cut
#print axioms BoundaryWords.mirrored_order

end BoundaryWords
end
