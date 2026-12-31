import AxialCopies.Unread
import AxialCopies.Tree
import PatchGap.Tile

/-! Record the geometry before fields or samples are evaluated. Reversal of a coarse bond uses the inverse of its positive sampled value. A fine square stores its actual oriented traversal. -/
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

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

structure Geometry (H : Type) (l m : ℕ) [NeZero l] [NeZero m] (S T J K I : Type)
    [Fintype J] [Fintype K] [Fintype I] where
  traversal : H → Plaquette (l*m) → List (Link (l*m) × Bool)
  target : H → Plaquette (l*m) → Finset (Plaquette (l*m))
  bond : H → Link m → Predictor (l*m) S T J K I
  forward : H → Link m → Bool
  extra : H → Link m → Finset (Link (l*m))
  squareBase : H → Plaquette (l*m) → Link (l*m)

def orient (forward : Bool) (g : SU2) := if forward then g else g⁻¹

variable (a : Geometry H l m S T J K I)

def Geometry.atRow : Label H (l*m) m → Coordinate (l*m)
  | (h, .inl (p,_,c)) => (a.squareBase h p,c)
  | (h, .inr (b,c)) =>
    ((root l (if a.forward h b then b.1 else advance b.1 b.2),b.2),c)

def Geometry.read : PatchGap.Reads H (l*m) m where
  square h p := PatchGap.possible (a.traversal h p)
  targets := a.target
  bond h b := (a.bond h b).links ∪ a.extra h b

def Geometry.Q (h : H) (b : Link m) (U : Config (l*m)) :=
  orient (a.forward h b) (predict (a.bond h b) U)

structure Positive (h : H) : Prop where
  traverse : ∀ p, a.traversal h p = loop (oriented p)
  base : ∀ p, (a.squareBase h p).1 = p.1
  forward : ∀ b, a.forward h b = true
  start : ∀ b, (a.bond h b).start = root l b.1
  finish : ∀ b, (a.bond h b).finish = root l (advance b.1 b.2)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.Geometry
#print axioms XuGap.AxialCopies.orient
#print axioms XuGap.AxialCopies.Geometry.atRow
#print axioms XuGap.AxialCopies.Geometry.read
#print axioms XuGap.AxialCopies.Geometry.Q
#print axioms XuGap.AxialCopies.Positive
