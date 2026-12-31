import OriginalActualLocalRepairPathFit851
import Mathlib.Tactic

/-! Actual Repair(1) local axial frame fit on a rectangular cell.
Only the literal square labels along the positive tail are used.
These are the actual plaquettes within the cell closure, not an
assumption of global raw weak links. -/
namespace XuGap.ActualLocalAxialFrameFit851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
 ActualNativeSignedPathStokes948 ActualNativePathEdit948
 ActualLocalRepairPathFit851
open scoped Matrix BigOperators
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]

def positiveSquares (x:Site n)(j:Fin 4):List (Fin 4)→List (FaceLabel n)
  | []=>[]
  | i::p=>(x,j,i)::positiveSquares (advance x i) j p

def positivePath (p:List (Fin 4)):List Step:=p.map Sum.inl

theorem positiveSquarePrice (U:Config n)(x:Site n)(j:Fin 4)(p:List (Fin 4)):
    signedSquarePrice U x (.inl j) (positivePath p)=((positiveSquares x j p).map (facePrice U)).sum:=by
  induction p generalizing x with
  | nil=>rfl
  | cons i p ih=>
    simp [positivePath,signedSquarePrice,positiveSquares,facePrice,squarePrice,stepEnd]
    simpa [positivePath] using ih (advance x i)

theorem positiveSquaresCount (x:Site n)(j:Fin 4)(p:List (Fin 4)):
    (positiveSquares x j p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons i p ih=>simp [positiveSquares,ih]

theorem localPositiveSquarePrice (U:Config n)(x:Site n)(j:Fin 4)(p:List (Fin 4))(t:ℝ)
    (h:∀f∈positiveSquares x j p,
      ActualNativeCurvatureChord851.chord (ActualU1GaugeAdmissionU01.plaquetteGroup U f.1 f.2.1 f.2.2)≤t):
    signedSquarePrice U x (.inl j) (positivePath p)≤2*(p.length:ℝ)*t:=by
  rw [positiveSquarePrice]
  induction p generalizing x with
  | nil=>simp [positiveSquares]
  | cons i p ih=>
    simp only [positiveSquares,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have ha:=actualFacePriceNative U (x,j,i)
    have hh:=h (x,j,i) (by simp [positiveSquares])
    have hp:=ih (advance x i) (fun f hf=>h f (by simp [positiveSquares,hf]))
    linarith

/-- At a genuine local axial frame, the edge error is bounded by
the exact number of positive swap hits in its tail. The inserted
axis position and all ordered transports remain on the native
physical coordinate lattice. -/
theorem actualLocalAxialFit (U:Config n)(root:Site n)(j:Fin 4)(pre p:List (Fin 4))(t:ℝ)
    (h:∀f∈positiveSquares (endSigned root (positivePath pre)) j p,
      ActualNativeCurvatureChord851.chord (ActualU1GaugeAdmissionU01.plaquetteGroup U f.1 f.2.1 f.2.2)≤t):
    ActualNativeCurvatureChord851.chord
      ((signedTransport U root (positivePath pre++positivePath p)*
         U (endSigned root (positivePath pre++positivePath p),j)) *
        (signedTransport U root (positivePath pre++(.inl j)::positivePath p))⁻¹)
      ≤2*(p.length:ℝ)*t:=by
  apply (ActualNativeGroupedPathPrice851.normalizedLeFrob _ _).trans
  rw [signedTransport_append,signedTransport_append,endSigned_append]
  rw [mul_assoc,ActualNativeNonabelianPathStokes948.chord_left]
  rw [ActualNativeSignedPathStokes948.chord_symm]
  have hs:=signedStokesChord U (endSigned root (positivePath pre)) (.inl j) (positivePath p)
  simp only [signedTransport,stepUnit,stepEnd] at *
  exact hs.trans (localPositiveSquarePrice U _ j p t h)

end
end XuGap.ActualLocalAxialFrameFit851
#print axioms XuGap.ActualLocalAxialFrameFit851.positiveSquarePrice
#print axioms XuGap.ActualLocalAxialFrameFit851.positiveSquaresCount
#print axioms XuGap.ActualLocalAxialFrameFit851.actualLocalAxialFit
