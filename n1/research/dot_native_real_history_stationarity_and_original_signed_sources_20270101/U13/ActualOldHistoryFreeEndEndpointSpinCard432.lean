import ActualOldHistoryFreeEndWeightedPathPrice432

/-! Complete actual Ep/Eh per-lift endpoint cardinality.
Each physical fine/coarse site count is paid once, then
actual four-spin and three-color endpoint factors. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)

theorem actualOldParticleFineEndpointSpinCard432(i:SpinSite M)(d:LiftVector):
    ((Finset.univ:Finset (SpinSite N)).filter
      (fun j=>actualOldParticleEndpointOK432 L hL i.1 j.1 d)).card≤4*L^4:=by
  classical
  let S:Finset (SpinSite N):=Finset.univ.filter fun j=>actualOldParticleEndpointOK432 L hL i.1 j.1 d
  let f:SpinSite N→(HistAlias L×Fin 4):=fun j=>(actualOldFreeEndFineResidue432 L hL j.1,j.2)
  have hi:Set.InjOn f ↑S:=by
    intro x hx y hy hxy
    have h1:=actualOldParticleFineResidueInjective432 L hL i.1 d
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (congrArg Prod.fst hxy)
    exact Prod.ext h1 (congrArg Prod.snd hxy)
  have hc:=Finset.card_le_card_of_injOn f (fun _ _=>Finset.mem_univ _) hi
  simpa [S,HistAlias,Fintype.card_fun,mul_comm] using hc

theorem actualOldHoleFineEndpointSpinCard432(j:SpinSite M)(d:LiftVector):
    ((Finset.univ:Finset (SpinSite N)).filter
      (fun i=>actualOldHoleEndpointOK432 L hL i.1 j.1 d)).card≤4*L^4:=by
  classical
  let S:Finset (SpinSite N):=Finset.univ.filter fun i=>actualOldHoleEndpointOK432 L hL i.1 j.1 d
  let f:SpinSite N→(HistAlias L×Fin 4):=fun i=>(actualOldFreeEndFineResidue432 L hL i.1,i.2)
  have hi:Set.InjOn f ↑S:=by
    intro x hx y hy hxy
    have h1:=actualOldHoleFineResidueInjective432 L hL j.1 d
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (congrArg Prod.fst hxy)
    exact Prod.ext h1 (congrArg Prod.snd hxy)
  have hc:=Finset.card_le_card_of_injOn f (fun _ _=>Finset.mem_univ _) hi
  simpa [S,HistAlias,Fintype.card_fun,mul_comm] using hc

theorem actualOldParticleCoarseEndpointSpinCard432(j:SpinSite N)(d:LiftVector):
    ((Finset.univ:Finset (SpinSite M)).filter
      (fun i=>actualOldParticleEndpointOK432 L hL i.1 j.1 d)).card≤4:=by
  classical
  let S:Finset(SpinSite M):=Finset.univ.filter fun i=>actualOldParticleEndpointOK432 L hL i.1 j.1 d
  have hi:Set.InjOn (Prod.snd:SpinSite M→Fin 4) ↑S:=by
    intro x hx y hy hxy
    exact Prod.ext (actualOldParticleCoarseEndpointUnique432 L hL hNM j.1 d x.1 y.1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2) hxy
  simpa [S] using Finset.card_le_card_of_injOn (Prod.snd:SpinSite M→Fin 4)
    (fun _ _=>Finset.mem_univ _) hi

theorem actualOldHoleCoarseEndpointSpinCard432(i:SpinSite N)(d:LiftVector):
    ((Finset.univ:Finset (SpinSite M)).filter
      (fun j=>actualOldHoleEndpointOK432 L hL i.1 j.1 d)).card≤4:=by
  classical
  let S:Finset(SpinSite M):=Finset.univ.filter fun j=>actualOldHoleEndpointOK432 L hL i.1 j.1 d
  have hi:Set.InjOn (Prod.snd:SpinSite M→Fin 4) ↑S:=by
    intro x hx y hy hxy
    exact Prod.ext (actualOldHoleCoarseEndpointUnique432 L hL hNM i.1 d x.1 y.1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2) hxy
  simpa [S] using Finset.card_le_card_of_injOn (Prod.snd:SpinSite M→Fin 4)
    (fun _ _=>Finset.mem_univ _) hi

end
end Step17Source.Occupied.Marked
