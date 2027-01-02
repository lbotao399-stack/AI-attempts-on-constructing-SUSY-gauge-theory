import TreePaths.Slice

/-! Exact tree-slice pushforward for any measurable root-invariant reading, including a whole array of simultaneous readings. The integral and integrability statements use no division by a partition function. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))
open ActualNativeLocalGapRow851 (pathReads stepRead)
variable {e : Link (l*m)} {s : Step}
open PatchGap (gauge)
open TreeSlice (travel)
variable (U : Config (l*m)) {V : Config (l*m)} (odd : l = 2*(l/2)+1)
open MeasureTheory
open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y] {F : Config (l*m) → Y}

def Invariant {Y : Type} (l : ℕ) [NeZero l] (m : ℕ) [NeZero m]
    (F : Config (l*m) → Y) : Prop :=
  ∀ u, fixed (l:=l) (m:=m) u → ∀ A, F (gauge u A) = F A

include odd in
omit [MeasurableSpace Y] in
theorem evaluate (a : Invariant l m F) :
    F (slice (edges σ l) (readback σ U)) = F U := by
  rw [reconstruct σ U odd]
  exact a (frame σ U) (rooted σ U odd) U

include odd in
theorem push (b : Measurable F) (a : Invariant l m F) :
    (linkMeasure (l*m)).map F =
      (haar (retained (edges σ l))).map (F ∘ slice (edges σ l)) := by
  have e : (F ∘ slice (edges σ l)) ∘ (fun A => readback σ A) = F :=
    funext fun U => evaluate σ U odd a
  rw [← (marginal σ l).map_eq,Measure.map_map (b.comp (slice_measurable _))
    (marginal σ l).measurable,e]

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.Invariant
#print axioms XuGap.TreePaths.evaluate
#print axioms XuGap.TreePaths.push
