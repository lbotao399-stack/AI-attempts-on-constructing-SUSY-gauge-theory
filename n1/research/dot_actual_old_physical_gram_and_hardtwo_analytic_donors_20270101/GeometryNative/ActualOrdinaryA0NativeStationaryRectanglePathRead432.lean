import ActualOrdinaryA0NativeStationaryRectangle432

/-! Native complete ordered rectangle path geometry. Same original
admitted physical stationary rectangle and actual all-order route
word (not a shortest torus route). Period injectivity only under
actual strict delay. The original sampled moving patch law remains
separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section

def actualA0NativeStationaryOrderedRoute432(σ:Equiv.Perm (Fin 4))(z:LiftVector):List Step:=
  axisRoute (σ 0) (z (σ 0))++axisRoute (σ 1) (z (σ 1))++
    axisRoute (σ 2) (z (σ 2))++axisRoute (σ 3) (z (σ 3))

theorem actualA0NativeStationaryOrderedRouteNet432(σ:Equiv.Perm (Fin 4))(z:LiftVector)(k:Fin 4):
    signedNet (actualA0NativeStationaryOrderedRoute432 σ z) k=z k:=by
  unfold actualA0NativeStationaryOrderedRoute432
  simp only [signedNet_append,axisRoute_net]
  calc
    _=∑i:Fin 4,(if σ i=k then z (σ i) else 0):=by rw [Fin.sum_univ_four]
    _=∑i:Fin 4,(if i=k then z i else 0):=Equiv.sum_comp σ (fun i=>if i=k then z i else 0)
    _=_:=by simp

theorem actualA0NativeStationaryOrderedRouteLength432(σ:Equiv.Perm (Fin 4))(z:LiftVector):
    (actualA0NativeStationaryOrderedRoute432 σ z).length=∑k:Fin 4,(z k).natAbs:=by
  unfold actualA0NativeStationaryOrderedRoute432 axisRoute
  simp only [List.length_append,List.length_replicate]
  calc
    _=∑i:Fin 4,(z (σ i)).natAbs:=by rw [Fin.sum_univ_four]
    _=_:=Equiv.sum_comp σ (fun i=>(z i).natAbs)

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "Rect"=>ActualA0NativeStationaryRectangle432 step
local notation "lift"=>actualA0NativeStationaryRectangleLift432 step

def actualA0NativeStationaryRectanglePoint432(root:A0NativeSite432 N)(a:Rect):A0NativeSite432 N:=
  fun k=>root k+(lift a k:ZMod N.val)

theorem actualA0NativeStationaryRectanglePointInj432(root:A0NativeSite432 N)
    (hPeriod:2*P<N.val):Function.Injective (actualA0NativeStationaryRectanglePoint432 step root):=by
  intro x y he
  apply actualA0NativeStationaryRectangleLiftInjective432 step
  funext k
  have hh:((lift x k:ZMod N.val))=(lift y k:ZMod N.val):=add_left_cancel (congrFun he k)
  have hd:= (ZMod.intCast_eq_intCast_iff_dvd_sub (lift x k) (lift y k) N.val).mp hh
  have hN:(2*P:ℤ)<N.val:=by exact_mod_cast hPeriod
  have hB:|lift y k-lift x k|<(N.val:ℤ):=by
    have hx:=abs_le.mp (actualA0NativeStationaryRectangleLiftBounds432 step x k)
    have hy:=abs_le.mp (actualA0NativeStationaryRectangleLiftBounds432 step y k)
    exact abs_lt.mpr (by omega)
  have hz:=Int.eq_zero_of_abs_lt_dvd hd hB
  omega

def actualA0NativeStationaryRectanglePairRoute432(σ:Equiv.Perm (Fin 4))(a b:Rect):List Step:=
  actualA0NativeStationaryOrderedRoute432 σ (fun k=>lift b k-lift a k)

theorem actualA0NativeStationaryRectanglePairEnd432(root:A0NativeSite432 N)
    (σ:Equiv.Perm (Fin 4))(a b:Rect):
    endSigned (actualA0OriginalNativeSiteOfCoord432 (actualA0NativeStationaryRectanglePoint432 step root a))
      (actualA0NativeStationaryRectanglePairRoute432 step σ a b)=
      actualA0OriginalNativeSiteOfCoord432 (actualA0NativeStationaryRectanglePoint432 step root b):=by
  rw [←actualA0OriginalNativeSiteCoordInv432 (endSigned _ _)]
  congr 1
  funext k
  rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeCoordSite432,
    actualA0NativeStationaryRectanglePairRoute432,actualA0NativeStationaryOrderedRouteNet432]
  unfold actualA0NativeStationaryRectanglePoint432
  simp only [Int.cast_sub]
  ring

theorem actualA0NativeStationaryRectanglePairLength432(σ:Equiv.Perm (Fin 4))(a b:Rect):
    (actualA0NativeStationaryRectanglePairRoute432 step σ a b).length≤8*P:=by
  rw [actualA0NativeStationaryRectanglePairRoute432,actualA0NativeStationaryOrderedRouteLength432]
  have h:∀k:Fin 4,(lift b k-lift a k).natAbs≤2*P:=by
    intro k
    have hx:=abs_le.mp (actualA0NativeStationaryRectangleLiftBounds432 step a k)
    have hy:=abs_le.mp (actualA0NativeStationaryRectangleLiftBounds432 step b k)
    omega
  calc
    _≤∑k:Fin 4,2*P:=Finset.sum_le_sum fun k _=>h k
    _=_:=by simp;nlinarith

theorem actualA0NativeStationaryRectangleRootRouteLength432(σ:Equiv.Perm (Fin 4))(a:Rect):
    (actualA0NativeStationaryOrderedRoute432 σ (lift a)).length≤4*P:=by
  rw [actualA0NativeStationaryOrderedRouteLength432]
  have h:∀k:Fin 4,(lift a k).natAbs≤P:=by
    intro k
    have hx:=abs_le.mp (actualA0NativeStationaryRectangleLiftBounds432 step a k)
    omega
  calc
    _≤∑k:Fin 4,P:=Finset.sum_le_sum fun k _=>h k
    _=_:=by simp

/-- Actual pair read list of the ordered physical rectangle paths.
All 24 orders retained; no lookup of numerical path data. -/
def actualA0NativeStationaryRectanglePairReads432(root:A0NativeSite432 N)
    (σ:Equiv.Perm (Fin 4))(a b:Rect):List (Link N.val):=
  actualA0OriginalNativeRouteReads432
    (actualA0OriginalNativeSiteOfCoord432 (actualA0NativeStationaryRectanglePoint432 step root a))
      (actualA0NativeStationaryRectanglePairRoute432 step σ a b)

theorem actualA0NativeStationaryRectanglePairReadLength432(root:A0NativeSite432 N)
    (σ:Equiv.Perm (Fin 4))(a b:Rect):
    (actualA0NativeStationaryRectanglePairReads432 step root σ a b).length≤8*P:=by
  unfold actualA0NativeStationaryRectanglePairReads432
  rw [actualA0OriginalNativeRouteReadLength432]
  exact actualA0NativeStationaryRectanglePairLength432 step σ a b

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryOrderedRouteNet432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryRectanglePointInj432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryRectanglePairEnd432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryRectanglePairReadLength432
