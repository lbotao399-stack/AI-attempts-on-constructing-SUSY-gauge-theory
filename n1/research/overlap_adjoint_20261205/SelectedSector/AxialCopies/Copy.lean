import AxialCopies.Boundary
import AxialCopies.Chord
import PatchGap.Gauge

/-! The copied connection takes the positive coarse link only at a forward cell crossing. The extension of a coarse gauge is constant in each fine cell. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

def copied (l : ℕ) [NeZero l] (o : Index) (V : Config m) : Config (l*m) :=
  fun e => if crosses l m o e.1 e.2 then V (cell l m o e.1,e.2) else 1

def extended (l : ℕ) [NeZero l] (o : Index) (g : Site m → SU2) :
    Site (l*m) → SU2 := g ∘ cell l m o

theorem copy_gauge (g : Site m → SU2) (V : Config m) :
    PatchGap.gauge (extended l o g) (copied l o V) = copied l o (PatchGap.gauge g V) := by
  funext e
  rcases e with ⟨x,i⟩
  simp only [PatchGap.gauge,extended,Function.comp_apply,copied,cell_advance]
  split <;> simp

theorem copy_step (V : Config m) (h : j ≠ i) :
    copied l o V (advance x i,j) =
      if crosses l m o x j then V (if crosses l m o x i then
        advance (cell l m o x) i else cell l m o x,j) else 1 := by
  simp only [copied,cell_advance,transverse h]

theorem copy_face (V : Config m) (x : Site (l*m)) (i j : Fin 4) :
    face (copied l o V) x i j =
      if crosses l m o x i ∧ crosses l m o x j then face V (cell l m o x) i j else 1 := by
  by_cases e : j = i
  · subst j
    simp [face]
  rw [face,copy_step V e,copy_step V (Ne.symm e)]
  by_cases hi : crosses l m o x i <;> by_cases hj : crosses l m o x j <;>
    simp [copied,hi,hj,face]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.copied
#print axioms XuGap.AxialCopies.extended
#print axioms XuGap.AxialCopies.copy_gauge
#print axioms XuGap.AxialCopies.copy_step
#print axioms XuGap.AxialCopies.copy_face
