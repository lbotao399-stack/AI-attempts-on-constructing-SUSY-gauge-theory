import Recovered.Dressed
import Recovered.Turn
import Recovered.Metric

/-! Endpoint control follows from actual path displacements, including a split at the block. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
open XuGap.ActualStationaryCompleteRosterHistory948
variable {H : RootedRoster k a}
open XuGap.ActualMagneticSignedPaths (stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
variable {P : Dressed H n}
def joined (P : Dressed H n) : Prop :=
  ∀ x y : Site n, ∃ l : List Step, endSite l x = y ∧
    ∀ j, ((displacement stepVector (l.map turnStep) j).natAbs:ℝ) ≤ H.d (P.sites x) (P.sites y)

theorem end_append (l r : List Step) (x : Site n) :
    endSite (l++r) x = endSite r (endSite l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => rw [List.cons_append,endSite,endSite,ih]

def through (P : Dressed H n) : Prop :=
  ∀ x y : Site n, ∃ l : H.L,
    let u := P.left (P.sites x) (P.sites y) l
    let v := P.right (P.sites x) (P.sites y) l
    u.base = x ∧ endSite u.steps u.base = v.base ∧ endSite v.steps v.base = y ∧
    ∀ j, ((displacement stepVector ((u.steps++v.steps).map turnStep) j).natAbs:ℝ) ≤
      H.d (P.sites x) (P.sites y)

theorem through_joined (h : through P) : joined P := by
  intro x y
  obtain ⟨l,f,g,k,e⟩ := h x y
  refine ⟨(P.left (P.sites x) (P.sites y) l).steps ++
    (P.right (P.sites x) (P.sites y) l).steps,?_,e⟩
  rw [f] at g
  rw [end_append,g,k]

theorem joined_span (h : joined P) (A : Config n) : span (P.transport A) := by
  apply lifted_span
  intro x y
  obtain ⟨l,e,b⟩ := h x y
  exact ⟨_,(end_turn l x).trans (congrArg (neutralSite n) e),b⟩

#print axioms XuGap.MagneticGrid.Recovered.joined
#print axioms XuGap.MagneticGrid.Recovered.end_append
#print axioms XuGap.MagneticGrid.Recovered.through
#print axioms XuGap.MagneticGrid.Recovered.through_joined
#print axioms XuGap.MagneticGrid.Recovered.joined_span

end XuGap.MagneticGrid.Recovered
end
