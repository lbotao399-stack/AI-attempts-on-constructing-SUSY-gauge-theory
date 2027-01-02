import ActualOldOrdinaryOriginalProductRoute432
import ActualOldNativeWeakPhysicalGeometry432
/-! All actual sorting-square lower corners are themselves
signed endpoints of the same prefix plus at most two negative
stored steps. Thus the original local plaquette ball of D+2
supplies the actual Stokes hWeak on all sorting swaps. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
variable {N:ℕ}[NeZero N]
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

theorem actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432(U:Config N)(x:XuGap.ActualFiniteSU2OverlapU01.Site N)
    (D:ℕ)(T:ℝ)(hT:0≤T)
    (h:∀y:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x) (toNativeSite y)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup U y i j)≤T):
    ∀(a:List Step),a.length≤D→∀s t:Step,squarePrice U (endSigned x a) s t≤2*T:=by
  have hAt(b:List Step)(hb:b.length≤D+2)(i j:Fin 4):
      ‖plaquette U (endSigned x b) i j-1‖≤2*T:=by
    have hh:=h _ ((actualOldNativeWeakEndpointRadius432 x b).trans hb) i j
    have he:plaquette U (endSigned x b) i j=fundamental (plaquetteGroup U (endSigned x b) i j):=by
      simp [plaquette,plaquetteGroup,fund_mul,fund_inv,Matrix.mul_assoc,Matrix.star_eq_conjTranspose]
    rw [he]
    change XuGap.ActualNativeNonabelianPathStokes948.chord (plaquetteGroup U (endSigned x b) i j) 1≤_
    rw [actualOldNativeFrobChordPhysical432]
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hT)
  intro a ha s t
  cases s with
  | inl i=>
    cases t with
    | inl j=>exact hAt a (by omega) i j
    | inr j=>
      have hh:=hAt (a++[.inr j]) (by simp;omega) i j
      simpa [squarePrice,endSigned_append,endSigned,stepEnd] using hh
  | inr i=>
    cases t with
    | inl j=>
      have hh:=hAt (a++[.inr i]) (by simp;omega) i j
      simpa [squarePrice,endSigned_append,endSigned,stepEnd] using hh
    | inr j=>
      have hh:=hAt (a++[.inr i,.inr j]) (by simp;omega) i j
      simpa [squarePrice,endSigned_append,endSigned,stepEnd] using hh

theorem actualOldOrdinaryOriginalCanonicalProductStokesBall432(U:Config N)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N)(y:Fin 4→ZMod N)(z w:LiftVector)
    (hy:actualOldOrdinaryOriginalRouteEnd432 N (toNativeSite x) (canonicalRoute z)=y)
    (T:ℝ)(hT:0≤T)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x) (toNativeSite v)≤
       (canonicalRoute z++canonicalRoute w).length+2*(canonicalRoute (z+w)).length+2→
       ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)(c e:Fin 3):
    let F:=actualOldOrdinaryOriginalTupleField432 U
    let g₁:=actualOldOrdinaryOriginalPathTransport432 N F (toNativeSite x) (canonicalRoute z)
    let g₂:=actualOldOrdinaryOriginalPathTransport432 N F y (canonicalRoute w)
    let g:=actualOldOrdinaryOriginalPathTransport432 N F (toNativeSite x) (canonicalRoute (z+w))
    ‖adMatrix (g₁*g₂) c e-adMatrix g c e‖≤
      4*(((canonicalRoute z++canonicalRoute w).length+2*(canonicalRoute (z+w)).length:ℕ):ℝ)^2*T:=by
  dsimp only []
  have hS:=actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432 U x _ T hT h
  have hp:=actualOldOrdinaryOriginalCanonicalProductStokes432 U x y z w hy (2*T) (by positivity) hS c e
  exact hp.trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalLocalSquareFromPhysicalBall432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCanonicalProductStokesBall432
