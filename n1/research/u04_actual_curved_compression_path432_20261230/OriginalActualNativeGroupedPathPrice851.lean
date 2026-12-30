import OriginalActualNativeSameLiftSeam851
import OriginalActualNativeAdjointPathLipschitz851
import OriginalActualCompletePathMatrix948
import Mathlib.Tactic

/-! Actual native grouped path coefficient. It reads only the stored
links of the two actual routes, preserves the actual AP sign, and
pays their same-lift comparison by quadratic length. Filling plaquettes
used in the estimate are not added as numerical reads. -/
namespace XuGap.ActualNativeGroupedPathPrice851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948 ActualNativePathEdit948
 ActualNativeSignedPathSeam948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]

def stepStoredLink (x:Site n):Step→Link n
  | .inl j=>(x,j)
  | .inr j=>(retreat x j,j)

def actualRouteReads (x:Site n):List Step→List (Link n)
  | []=>[]
  | s::p=>stepStoredLink x s::actualRouteReads (stepEnd x s) p

theorem routeReads_append (x:Site n)(p q:List Step):
    actualRouteReads x (p++q)=actualRouteReads x p++actualRouteReads (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualRouteReads,endSigned,ih]

theorem actualTransportReads (U V:Config n)(x:Site n)(p:List Step)
    (h:∀l∈actualRouteReads x p,U l=V l):signedTransport U x p=signedTransport V x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at h
    have hs:stepUnit U x s=stepUnit V x s:=by
      have hv:=h (stepStoredLink x s) (Or.inl rfl)
      cases s with
      | inl j=>exact hv
      | inr j=>exact congrArg Inv.inv hv
    simp only [signedTransport,hs,ih _ (fun l hl=>h l (Or.inr hl))]

def actualRouteEntry (U:Config n)(x:Site n)(p:List Step)(a b:Fin 3):ℂ:=
  signedPathSeam x p*adMatrix (signedTransport U x p) a b

theorem actualRouteEntryReads (U V:Config n)(x:Site n)(p:List Step)(a b:Fin 3)
    (h:∀l∈actualRouteReads x p,U l=V l):actualRouteEntry U x p a b=actualRouteEntry V x p a b:=by
  rw [actualRouteEntry,actualRouteEntry,actualTransportReads U V x p h]

theorem actualColorComposition (U:Config n)(x:Site n)(p q:List Step)(a b:Fin 3):
    ∑ k:Fin 3,actualRouteEntry U x p a k*actualRouteEntry U (endSigned x p) q k b=
      actualRouteEntry U x (p++q) a b:=by
  unfold actualRouteEntry
  rw [seamAppend,signedTransport_append,adjoint_mul,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _=>by ring)

/-- Frobenius chord of the exact prior same-lift native chain dominates
native normalized operator chord; both are from the same literal
fundamental matrix, not an independent Lipschitz oracle. -/
theorem normalizedLeFrob (u v:SU2):
    ActualNativeCurvatureChord851.chord (u*v⁻¹)≤ActualNativeNonabelianPathStokes948.chord u v:=by
  let w:=u*v⁻¹
  have h:=ActualNativeNonabelianPathStokes948.chord_right u v v⁻¹
  rw [mul_inv_cancel] at h
  change ActualNativeNonabelianPathStokes948.chord w 1=ActualNativeNonabelianPathStokes948.chord u v at h
  rw [←h,ActualNativeSignedPathStokes948.chord_symm]
  unfold ActualNativeNonabelianPathStokes948.chord
  change ActualNativeCurvatureChord851.chord (u*v⁻¹)≤_ 
  have he : fundamental (1:SU2)=1:=rfl
  rw [he,ActualNativeNonabelianPathStokes948.frob_trace]
  rw [show (1-fundamental w)ᴴ*(1-fundamental w)=((2-traceReal (fundamental w):ℝ):ℂ) • (1:Mat2) from fundamental_chord_matrix w]
  change Real.sqrt (2-traceReal (fundamental w))≤Real.sqrt (((Matrix.trace (((2-traceReal (fundamental w):ℝ):ℂ) • (1:Mat2))).re))
  apply Real.sqrt_le_sqrt
  simp [Matrix.trace]
  linarith [fundamental_trace_le w]

/-- One grouped difference, with physical seam retained and no extra
numerical plaquette read introduced by its proof-only filling. -/
theorem actualSameLiftEntryPrice (U:Config n)(x:Site n)(p q:List Step)(a b:Fin 3)(d:ℝ)
    (hd:0≤d)(hLift:SameLift p q)
    (hweak:∀ x j i, ‖plaquette U x j i-1‖≤d):
    ‖actualRouteEntry U x p a b-actualRouteEntry U x q a b‖≤2*((p.length+2*q.length:ℕ):ℝ)^2*d:=by
  unfold actualRouteEntry
  rw [sameLiftSeam x p q hLift,←mul_sub,norm_mul,seamNorm,one_mul]
  calc
    _≤2*ActualNativeCurvatureChord851.chord (signedTransport U x p*(signedTransport U x q)⁻¹):=actualAdjointEntryChord _ _ a b
    _≤2*ActualNativeNonabelianPathStokes948.chord (signedTransport U x p) (signedTransport U x q):=mul_le_mul_of_nonneg_left (normalizedLeFrob _ _) (by norm_num)
    _≤_:=by
      have h:=sameLiftChord U x p q hLift d hd hweak
      linarith

end
end XuGap.ActualNativeGroupedPathPrice851
#print axioms XuGap.ActualNativeGroupedPathPrice851.actualTransportReads
#print axioms XuGap.ActualNativeGroupedPathPrice851.actualColorComposition
#print axioms XuGap.ActualNativeGroupedPathPrice851.actualSameLiftEntryPrice
