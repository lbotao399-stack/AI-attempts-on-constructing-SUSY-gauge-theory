import FrameComparison.Output

/-! After s groups of the specified coordinate order, the visited lifted label has the target coordinates already passed and the start coordinates elsewhere. -/
namespace XuGap.PatchPaths
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open Step17Source.Occupied.Marked (actualOldRawPatchUnit432 ActualOldRawPatchEdge432 ActualOldRawPatchFace432)
open AxialSupply (Box room up site lift rise stay axis_more axis_less reaches)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute actualOrderedRelativeEndpoint)
open scoped Classical

def mixed (σ : FrameOrder) (s : ℕ) (a x : Box p) : Box p :=
  fun i => if (σ.symm i).val < s then x i else a i

theorem first (σ : FrameOrder) (a x : Box p) : mixed σ 0 a x = a := by
  funext i
  simp [mixed]

theorem last (σ : FrameOrder) (a x : Box p) : mixed σ 4 a x = x := by
  funext i
  simp [mixed,(σ.symm i).isLt]

theorem current (σ : FrameOrder) (a x : Box p) (j : Fin 4) :
    mixed σ j.val a x (σ j) = a (σ j) := by simp [mixed]

theorem later (σ : FrameOrder) (a x : Box p) {i j : Fin 4} (h : j < i) :
    mixed σ j.val a x (σ i) = a (σ i) := by
  simp [mixed,show ¬i.val < j.val by omega]

theorem more (σ : FrameOrder) (a x : Box p) (j : Fin 4) :
    mixed σ (j.val+1) a x = update (mixed σ j.val a x) (σ j) (x (σ j)) := by
  funext i
  by_cases e : i = σ j
  · simp [mixed,e]
  have o : σ.symm i ≠ j := by simpa using (σ.symm.injective.ne e)
  have eq : (σ.symm i).val < j.val+1 ↔ (σ.symm i).val < j.val := by omega
  simp only [Function.update_of_ne e,mixed,eq]

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.mixed
#print axioms XuGap.PatchPaths.first
#print axioms XuGap.PatchPaths.last
#print axioms XuGap.PatchPaths.current
#print axioms XuGap.PatchPaths.later
#print axioms XuGap.PatchPaths.more
