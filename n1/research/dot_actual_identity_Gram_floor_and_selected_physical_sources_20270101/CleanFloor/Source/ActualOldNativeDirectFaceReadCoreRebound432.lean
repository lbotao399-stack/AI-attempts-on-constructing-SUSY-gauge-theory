import ActualOldNativeRegisteredFaceAnchorRebound432
import ActualOldNativeIdentityInputRowBankRebound432

/-! Literal geometry-only split of actual selected curvature
stored link reads and old face potential (B7 source). Exact
same actualRouteReads, including reverse stored predecessors.
Full numerical module must import rather than redeclare. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable {n:ℕ}[NeZero n]
def routeStoredLink (x:Site n)(s:Step):Link n:=
  match s with
  | .inl j=>(x,j)
  | .inr j=>(retreat x j,j)

def routeStoredLinks (x:Site n)(p:List Step):List (Link n):=
  match p with
  | []=>[]
  | s::q=>routeStoredLink x s::routeStoredLinks (stepEnd x s) q

def nativeSelectedFaceRoute (μ ν:Fin 4):List Step:=
  [.inl μ,.inl ν,.inr μ,.inr ν]

theorem actualOldRouteStoredLinksEq432(x:Site n)(p:List Step):
    routeStoredLinks x p=actualRouteReads x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [routeStoredLinks,actualRouteReads,ih]
    cases s <;> rfl
end
end Step17Source.Occupied.HardTwo
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldOrdinaryFacePotential432 (f:RegisteredFace N.val):Finset (Link N.val):=
  (routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0)
    (orderedFaceAxis f.2 1))).toFinset

theorem actualOldDirectFaceReadReach432(f:RegisteredFace N.val)(e:Link N.val)
    (he:e∈actualOldOrdinaryFacePotential432 f):
    actualOldNativeReach432 f.1 e.1 4∧
      actualOldNativeReach432 f.1 (advance e.1 e.2) 4:=by
  unfold actualOldOrdinaryFacePotential432 at he
  rw [actualOldRouteStoredLinksEq432] at he
  have h:=actualOldNativeReadEndpointsReach432 f.1
    (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)) e (List.mem_toFinset.mp he)
  simpa [nativeSelectedFaceRoute] using h

theorem actualOldDirectFacePotentialCard432(f:RegisteredFace N.val):
    (actualOldOrdinaryFacePotential432 f).card≤4:=by
  unfold actualOldOrdinaryFacePotential432
  exact (List.toFinset_card_le _).trans (by rw [actualOldRouteStoredLinksEq432]; simp [nativeSelectedFaceRoute,actualRouteReads])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldDirectFaceReadReach432
#print axioms Step17Source.Occupied.Marked.actualOldDirectFacePotentialCard432
