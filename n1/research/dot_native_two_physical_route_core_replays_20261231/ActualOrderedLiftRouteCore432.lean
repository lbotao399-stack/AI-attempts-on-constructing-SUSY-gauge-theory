import OriginalActualNativeCanonicalLiftPath851

noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

abbrev FrameOrder:=Equiv.Perm (Fin 4)

def actualOrderedLiftRoute (σ:FrameOrder)(z:LiftVector):List Step:=
  axisRoute (σ 0) (z (σ 0))++axisRoute (σ 1) (z (σ 1))++
  axisRoute (σ 2) (z (σ 2))++axisRoute (σ 3) (z (σ 3))

theorem actualOrderedLiftNet (σ:FrameOrder)(z:LiftVector)(j:Fin 4):
    signedNet (actualOrderedLiftRoute σ z) j=z j:=by
  calc
    _=∑k:Fin 4,if σ k=j then z (σ k) else 0:=by
      simp [actualOrderedLiftRoute,signedNet_append,axisRoute_net,Fin.sum_univ_four,add_assoc]
    _=∑k:Fin 4,if k=j then z k else 0:=Equiv.sum_comp σ (fun k:Fin 4=>if k=j then z k else 0)
    _=_:=by simp

end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actualOrderedLiftNet
