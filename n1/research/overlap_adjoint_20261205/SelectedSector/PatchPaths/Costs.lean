import PatchPaths.Ordered

/-! The price is the displacement of a positive interior edge in the chosen comparison frame. Endpoints with no outgoing edge pay zero. -/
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
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
variable (g : Box p → SU2) (σ : FrameOrder)
open AxialCopies (distance relative left_iso right_iso)

def edge (x : Box p) (i : Fin 4) :=
  if room x i then distance (g x * U (site R b x,i)) (g (up x i)) else 0

theorem edge_nonneg (x : Box p) (i : Fin 4) : 0 ≤ edge R b U g x i := by
  unfold edge
  split
  · rw [← relative]
    exact Real.sqrt_nonneg _
  exact le_rfl

def links := ∑ x, ∑ i, edge R b U g x i

def excess (a x : Box p) := distance (g a * word R b U σ a x) (g x)

theorem same (a : Box p) : excess R b U g σ a a = 0 := by
  have e : word R b U σ a a = 1 := by
    rw [word,sub_self]
    rfl
  rw [excess,e,mul_one,← relative,mul_inv_cancel,AxialCopies.unit_chord]

theorem one {a x : Box p} {j : Fin 4} (h : room x (σ j))
    (tail : ∀ i, j < i → x (σ i) = a (σ i)) :
    |excess R b U g σ a (up x (σ j)) - excess R b U g σ a x| ≤ edge R b U g x (σ j) := by
  rw [excess,excess,edge,if_pos h,aligned R b U σ h tail,← mul_assoc]
  have eq := AxialSupply.compare (g (up x (σ j))) (g x * U (site R b x,σ j))
    (g a * word R b U σ a x * U (site R b x,σ j))
  rw [right_iso,AxialCopies.reverse (g (up x (σ j))),AxialCopies.reverse (g x)] at eq
  exact eq

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.edge
#print axioms XuGap.PatchPaths.edge_nonneg
#print axioms XuGap.PatchPaths.links
#print axioms XuGap.PatchPaths.excess
#print axioms XuGap.PatchPaths.same
#print axioms XuGap.PatchPaths.one
