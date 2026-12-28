import XuGap.PlacedCore
import XuGap.PairSlice

/-!
# Graded exchange on a common time window at two sites
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (e : GapScale) {A B : CoreField S.resolution.smooth}
    {p q : Bool} {x y : Spatial} {r R : ℝ} {b : ContDiffBump (0:ℝ)}

theorem columnBall_time (hr : r+b.rOut ≤ R)
    (y : Spatial) {t : ℝ} (ht : |t| < b.rOut) :
    translated (scaledPosition e t 0) (columnBall e r y) ⊆ columnBall e R y := by
  have hn : b.normed volume t ≠ 0 := by
    change t ∈ Function.support (b.normed volume)
    rwa [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  have he : scaledPosition e t y = scaledPosition e t 0 + (e:ℝ)⁻¹ • spaceVector y := by
    change _ = _ + (e:ℝ)⁻¹ • jointVector (0,y)
    rw [scaledPosition,scaledPosition,← smul_add,← map_add]
    simp
  refine Subset.trans ?_ (columnBall_shift e b hr y hn)
  intro z hz
  change z - scaledPosition e t 0 ∈ columnBall e r y at hz
  change z - scaledPosition e t y ∈ columnBall e r 0
  simpa only [he,columnBall,map_zero,smul_zero,Metric.mem_closedBall,dist_eq_norm,
    sub_zero,← sub_sub] using hz

theorem ContinuumSector.time_local (ha : LocalCorePair X.fields (columnBall e r y) p A)
    (hr : r+b.rOut ≤ R) {t : ℝ} (ht : |t| < b.rOut) :
    LocalCorePair X.fields (columnBall e R y) p (A.atTime e t) := by
  have h := X.carries_shift (scaledPosition e t 0) (columnBall e r y)
  have hi := columnBall_time e hr y ht
  exact ⟨(h.polynomial ha.1).enlarge hi,(h.polynomial ha.2).enlarge hi⟩

def ContinuumSector.spaced {m : ℕ} {C : ℝ}
    (ha : LocalCorePair X.fields (columnBall e r 0) p A)
    (hb : LocalCorePair X.fields (columnBall e r 0) q B)
    (hs : 6*(r+b.rOut) < ‖y-x‖)
    (h : SliceGrowth (A.corner e) m C) (g : SliceGrowth (B.corner e) m C) :
    PolynomialPair S e m C b where
  left := A.placed e x
  right := B.placed e y
  p := p
  q := q
  first := by rw [CoreField.placed_corner]; exact h.place e x
  second := by rw [CoreField.placed_corner]; exact g.place e y
  gap t s ht hu :=
    (X.time_local e (X.placed_local e A x ha) le_rfl ht).1.spacelike
      (X.time_local e (X.placed_local e B y hb) le_rfl hu).1 (columnBall_apart e _ hs)

#print axioms XuGap.columnBall_time
#print axioms XuGap.ContinuumSector.time_local

end XuGap
