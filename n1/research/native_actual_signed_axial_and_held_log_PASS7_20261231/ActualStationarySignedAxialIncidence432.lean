import OriginalActualNativeSignedPathStokes948
import OriginalActualNativeAdditiveAxialCurl851
import Mathlib.Tactic

namespace XuGap.ActualStationarySignedAxialIncidence432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def signedAdditiveStep (a:Cochain n)(x:Site n):Step→ℝ
  | .inl j=>a (x,j)
  | .inr j=> -a (retreat x j,j)

def signedAdditivePath (a:Cochain n)(x:Site n):List Step→ℝ
  | []=>0
  | s::p=>signedAdditiveStep a x s+signedAdditivePath a (stepEnd x s) p

structure StationarySquareHit (n:ℕ) where
  base:Site n
  first : Fin 4
  second : Fin 4
  sign:ℤ

def StationarySquareHit.eval (a:Cochain n)(h:StationarySquareHit n):ℝ:=
  (h.sign:ℝ)*curl a h.base h.first h.second

/-- Actual lower lifted corner and sign for each of the four possible
signed swaps. All positive stored curvature faces keep their own order.
Same-axis faces contribute exactly zero, not an invented flag. -/
def actualStationarySignedSquare (x:Site n):Step→Step→StationarySquareHit n
  | .inl j,.inl i=>⟨x,j,i,1⟩
  | .inl j,.inr i=>⟨retreat x i,j,i,-1⟩
  | .inr j,.inl i=>⟨retreat x j,j,i,-1⟩
  | .inr j,.inr i=>⟨retreat (retreat x j) i,j,i,1⟩

/-- A product-order exchange is a single signed actual curvature
coordinate, in the original link linearization. -/
theorem actualStationarySignedSwap (a:Cochain n)(x:Site n)(s t:Step):
    signedAdditiveStep a x s+signedAdditiveStep a (stepEnd x s) t-
      (signedAdditiveStep a x t+signedAdditiveStep a (stepEnd x t) s)=
      StationarySquareHit.eval a (actualStationarySignedSquare x s t):=by
  rcases s with j|j <;> rcases t with i|i
  · simp [signedAdditiveStep,stepEnd,actualStationarySignedSquare,
      StationarySquareHit.eval,curl] <;> ring
  · simp [signedAdditiveStep,stepEnd,actualStationarySignedSquare,
      StationarySquareHit.eval,curl,advance_retreat,advance_retreat_comm] <;> ring
  · simp [signedAdditiveStep,stepEnd,actualStationarySignedSquare,
      StationarySquareHit.eval,curl,advance_retreat,advance_retreat_comm] <;> ring
  · let z:=retreat (retreat x j) i
    have hA:advance z j=retreat x i:=by
      dsimp [z]
      rw [retreat_comm x j i,advance_retreat]
    have hB:advance z i=retreat x j:=advance_retreat _ _
    have he:retreat (retreat x i) j=z:=retreat_comm x i j
    simp only [signedAdditiveStep,stepEnd,actualStationarySignedSquare,
      StationarySquareHit.eval]
    change (-a (retreat x j,j))+(-a (z,i))-
      ((-a (retreat x i,i))+(-a (retreat (retreat x i) j,j)))=
      ((1:ℤ):ℝ)*curl a z j i
    rw [he]
    simp only [Int.cast_one,one_mul,curl,hA,hB]
    ring

/-- Ordered list of actual signed hits when one edge passes a literal
signed tail. No cancellation of repeated physical face IDs. -/
def actualStationarySignedHits (x:Site n)(s:Step):
    List Step→List (StationarySquareHit n)
  | []=>[]
  | t::p=>actualStationarySignedSquare x s t::
    actualStationarySignedHits (stepEnd x t) s p

theorem actualStationarySignedHits_length (x:Site n)(s:Step)(p:List Step):
    (actualStationarySignedHits x s p).length=p.length:=by
  induction p generalizing x <;> simp [actualStationarySignedHits, *]

theorem actualStationarySignedStokes (a:Cochain n)(x:Site n)(s:Step)(p:List Step):
    signedAdditiveStep a x s+signedAdditivePath a (stepEnd x s) p-
      signedAdditivePath a x p-signedAdditiveStep a (endSigned x p) s=
      ((actualStationarySignedHits x s p).map (StationarySquareHit.eval a)).sum:=by
  induction p generalizing x with
  | nil=>simp [signedAdditivePath,endSigned,actualStationarySignedHits]
  | cons t p ih=>
    simp only [signedAdditivePath,endSigned,actualStationarySignedHits,List.map_cons,List.sum_cons]
    rw [signed_step_comm x s t]
    linarith [actualStationarySignedSwap a x s t,ih (stepEnd x t)]

theorem signedAdditivePath_append (a:Cochain n)(x:Site n)(p q:List Step):
    signedAdditivePath a x (p++q)=signedAdditivePath a x p+
      signedAdditivePath a (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>simp [signedAdditivePath,endSigned]
  | cons s p ih=>
    simp only [List.cons_append,signedAdditivePath,endSigned]
    rw [ih (stepEnd x s),add_assoc]

/-- The actual signed axial stored-edge circulation is a list of
literal signed square hits. The edge insertion coincides with the
chosen axial route except for the true centered wrap winding. -/
theorem actualStationarySignedAxialRow (a:Cochain n)(root:Site n)
    (s:Step)(pre tail:List Step):
    signedAdditiveStep a (endSigned root (pre++tail)) s-
      (signedAdditivePath a root (pre++s::tail)-
       signedAdditivePath a root (pre++tail))=
      -((actualStationarySignedHits (endSigned root pre) s tail).map
        (StationarySquareHit.eval a)).sum:=by
  rw [endSigned_append,signedAdditivePath_append,signedAdditivePath_append]
  simp only [signedAdditivePath]
  linarith [actualStationarySignedStokes a (endSigned root pre) s tail]

end
end XuGap.ActualStationarySignedAxialIncidence432
#print axioms XuGap.ActualStationarySignedAxialIncidence432.actualStationarySignedSwap
#print axioms XuGap.ActualStationarySignedAxialIncidence432.actualStationarySignedStokes
#print axioms XuGap.ActualStationarySignedAxialIncidence432.actualStationarySignedAxialRow


