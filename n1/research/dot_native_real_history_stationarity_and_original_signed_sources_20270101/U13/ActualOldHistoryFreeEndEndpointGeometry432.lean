import ActualOldHistoryPhysicalCell432
import ActualOldHistoryBandColumnPathPrice432

/-! Actual free-end periodic endpoint cardinality. At fixed
fine endpoint and Fourier lift exactly at most one coarse
site, and at fixed coarse endpoint at most L^4 fine sites
by true centered residues. No period factor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)

theorem actualOldFreeEndSmoothRootInjective432:
    Function.Injective (actualSmoothRoot (N:=N)(M:=M) L):=by
  intro x y he
  funext i
  apply ZMod.val_injective
  have hx:L*(x i).val+(L-1)/2<N.val:=by
    rw [hNM]
    have hxi: (x i).val<M.val:=ZMod.val_lt _
    have hh:(L-1)/2<L:=by omega
    calc
      _<L*((x i).val+1):=by rw [Nat.mul_succ];omega
      _≤L*M.val:=Nat.mul_le_mul_left L (by omega)
  have hy:L*(y i).val+(L-1)/2<N.val:=by
    rw [hNM]
    have hyi:(y i).val<M.val:=ZMod.val_lt _
    have hh:(L-1)/2<L:=by omega
    calc
      _<L*((y i).val+1):=by rw [Nat.mul_succ];omega
      _≤L*M.val:=Nat.mul_le_mul_left L (by omega)
  have hi:=congrArg (fun z:Paper.Lattice N=>(z i).val) he
  simp only [actualSmoothRoot,ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at hi
  exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_right_cancel hi)

/-- Both physical free-end orientations share the exact centered
fine residue of their one fine endpoint; actual endpoint spin
is not a separate residue. -/
def actualOldFreeEndFineResidue432(x:Paper.Lattice N):HistAlias L:=
  (actualFineCellIndex L hL (x,0)).1

def actualOldParticleEndpointOK432(i:Paper.Lattice M)(j:Paper.Lattice N)(d:LiftVector):Prop:=
  actualOccupiedPaperRouteEnd (actualSmoothRoot L i)
    (canonicalRoute (actualFreeEndLift L hL (j,0) d true))=j

def actualOldHoleEndpointOK432(i:Paper.Lattice N)(j:Paper.Lattice M)(d:LiftVector):Prop:=
  actualOccupiedPaperRouteEnd i
    (canonicalRoute (actualFreeEndLift L hL (i,0) d false))=actualSmoothRoot L j

theorem actualOldParticleCoarseEndpointUnique432(j:Paper.Lattice N)(d:LiftVector):
    ∀x y:Paper.Lattice M,actualOldParticleEndpointOK432 L hL x j d→
      actualOldParticleEndpointOK432 L hL y j d→x=y:=by
  intro x y hx hy
  obtain ⟨s,hs,huniq⟩:=actualOldHistoryRouteEndSourceUnique432 j
    (canonicalRoute (actualFreeEndLift L hL (j,0) d true))
  apply actualOldFreeEndSmoothRootInjective432 L hL hNM
  exact (huniq _ hx).trans (huniq _ hy).symm

theorem actualOldHoleCoarseEndpointUnique432(i:Paper.Lattice N)(d:LiftVector):
    ∀x y:Paper.Lattice M,actualOldHoleEndpointOK432 L hL i x d→
      actualOldHoleEndpointOK432 L hL i y d→x=y:=by
  intro x y hx hy
  exact actualOldFreeEndSmoothRootInjective432 L hL hNM (hx.symm.trans hy)

theorem actualOldParticleFineResidueInjective432(i:Paper.Lattice M)(d:LiftVector):
    Set.InjOn (actualOldFreeEndFineResidue432 L hL)
      {j:Paper.Lattice N|actualOldParticleEndpointOK432 L hL i j d}:=by
  intro x hx y hy hxy
  have hh:actualFreeEndLift L hL (x,0) d true=actualFreeEndLift L hL (y,0) d true:=by
    simp [actualFreeEndLift,←actualOldFreeEndFineResidue432,hxy]
  unfold actualOldParticleEndpointOK432 at hx hy
  rw [hh] at hx
  exact hx.symm.trans hy

theorem actualOldHoleFineResidueInjective432(j:Paper.Lattice M)(d:LiftVector):
    Set.InjOn (actualOldFreeEndFineResidue432 L hL)
      {i:Paper.Lattice N|actualOldHoleEndpointOK432 L hL i j d}:=by
  intro x hx y hy hxy
  have hh:actualFreeEndLift L hL (x,0) d false=actualFreeEndLift L hL (y,0) d false:=by
    simp [actualFreeEndLift,←actualOldFreeEndFineResidue432,hxy]
  obtain ⟨s,hs,huniq⟩:=actualOldHistoryRouteEndSourceUnique432 (actualSmoothRoot L j)
    (canonicalRoute (actualFreeEndLift L hL (y,0) d false))
  unfold actualOldHoleEndpointOK432 at hx hy
  rw [hh] at hx
  exact (huniq _ hx).trans (huniq _ hy).symm

end
end Step17Source.Occupied.Marked
