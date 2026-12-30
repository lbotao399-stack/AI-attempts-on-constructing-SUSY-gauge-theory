import OriginalActualCompletePathDecoration948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
open XuGap.MagneticGrid OriginalOffcapInheritedThreeListPair948
variable {s f n o : Type} [Fintype s] [DecidableEq s] [Fintype f]
  [Fintype n] [Fintype o] [LT n]

/-- Original selected complete path row, with all real physical paths
supplied separately (including complementary occupied path source N).
This is the finite preintegration matching sum, not an assumed bound
on its signed numerical matrix. -/
theorem actualCompletePhysicalMatching (key : s ↪ n)
    (side : n → ActualList) (Y : PathMatrix n f) (M N : PathMatrix f f)
    (X : PathMatrix f n) (O : PathMatrix n o) (a y b x h : ℝ)
    (hy : 0 < y) (hb : 0 < b) (hx : 0 < x) (hh : 0 < h)
    (hY : PathBoth Y y) (hM : PathBoth M b) (hN : PathBoth N b)
    (hX : PathBoth X x) (hO : PathRow O a) :
    let C := continuedPath side (orderedPath Y M N X)
    (∑ d : ∀ k, SlotPath O C (key k),
      actualValidPathBareWeight851 key (fun k => slotDec O C (key k))
        (fun k => slotWeight O C h (key k)) d) ≤
      (a+2*(Real.sqrt (4*y*b*x)/h))^(Fintype.card s) := by
  dsimp only
  have hp := orderedPathBoth Y M N X y b x hy.le hb.le hx.le hY hM hN hX
  have hc := continuedPathBoth side _ (2*y*b*x) hp
  have hpos : 0 < 4*y*b*x := by positivity
  apply actualSlotPathAggregate key _ _ a (4*y*b*x) h hpos hh hO
  have he : 2*(2*y*b*x) = 4*y*b*x := by ring
  rw [he] at hc
  exact hc.1

end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.actualCompletePhysicalMatching
