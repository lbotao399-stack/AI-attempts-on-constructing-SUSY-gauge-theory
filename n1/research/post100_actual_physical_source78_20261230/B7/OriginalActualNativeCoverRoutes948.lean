import OriginalActualNativePermPath948
import OriginalActualNativeReversePath948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped BigOperators
namespace XuGap.OriginalActualNativeCoverRoutes948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativePathEdit948
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq

abbrev Lift := Fin 4→ℤ
abbrev Order := Equiv.Perm (Fin 4)

def axisRun (d:Lift) (i:Fin 4) : List Step :=
  if 0≤d i then List.replicate (d i).natAbs (.inl i)
  else List.replicate (d i).natAbs (.inr i)

def coverRoute (d:Lift) (σ:Order) : List Step :=
  axisRun d (σ 0) ++ axisRun d (σ 1) ++ axisRun d (σ 2) ++ axisRun d (σ 3)

def liftLength (d:Lift) : ℕ := ∑ i,(d i).natAbs

def liftedNet (p:List Step) (i:Fin 4) : ℤ :=
  (p.count (.inl i):ℤ)-(p.count (.inr i):ℤ)

theorem axisRun_length (d:Lift) (i:Fin 4) : (axisRun d i).length=(d i).natAbs := by
  unfold axisRun
  split <;> simp

theorem coverRoute_length (d:Lift) (σ:Order) :
    (coverRoute d σ).length=liftLength d := by
  unfold coverRoute liftLength
  simp only [List.length_append,axisRun_length]
  simpa only [Fin.sum_univ_four] using Equiv.sum_comp σ (fun i=>(d i).natAbs)

theorem liftedNet_append (p q:List Step) (i:Fin 4) :
    liftedNet (p++q) i=liftedNet p i+liftedNet q i := by
  unfold liftedNet
  simp only [List.count_append,Int.natCast_add]
  ring

theorem axisRun_net (d:Lift) (i j:Fin 4) :
    liftedNet (axisRun d i) j=if i=j then d i else 0 := by
  by_cases hij:i=j
  · subst j
    by_cases hs:0≤d i
    · simp [axisRun,hs,liftedNet,List.count_replicate,Int.natAbs_of_nonneg hs]
    · simp [axisRun,hs,liftedNet,List.count_replicate]
      rw [abs_of_neg (lt_of_not_ge hs)]
      simp
  · by_cases hs:0≤d i
    · simp [axisRun,hs,hij,Ne.symm hij,liftedNet,List.count_replicate,beq_iff_eq]
    · simp [axisRun,hs,hij,Ne.symm hij,liftedNet,List.count_replicate,beq_iff_eq]

theorem coverRoute_net (d:Lift) (σ:Order) (j:Fin 4) :
    liftedNet (coverRoute d σ) j=d j := by
  unfold coverRoute
  simp only [liftedNet_append,axisRun_net]
  calc
    _ = ∑ i:Fin 4, (if σ i=j then d (σ i) else 0) := by rw [Fin.sum_univ_four]
    _ = ∑ i:Fin 4, (if i=j then d i else 0) := Equiv.sum_comp σ (fun i=>if i=j then d i else 0)
    _ = d j := by simp

/-- Actual literal generated paired occurrences, regardless of
nonzero winding. The reference route has the entire lifted sum,
not the shortest native endpoint displacement. -/
theorem pair_sameLift (d e:Lift) (σ τ ρ:Order) :
    SameLift (coverRoute d σ++coverRoute e τ) (coverRoute (d+e) ρ) := by
  intro j
  have h:=liftedNet_append (coverRoute d σ) (coverRoute e τ) j
  rw [coverRoute_net,coverRoute_net] at h
  have hq:=coverRoute_net (d+e) ρ j
  change liftedNet _ j=d j+e j at hq
  rw [← hq] at h
  unfold liftedNet at h
  have he : ((coverRoute d σ++coverRoute e τ).count (.inl j):ℤ)+
      ((coverRoute (d+e) ρ).count (.inr j):ℤ)=
      ((coverRoute (d+e) ρ).count (.inl j):ℤ)+
      ((coverRoute d σ++coverRoute e τ).count (.inr j):ℤ) := by linarith
  exact_mod_cast he

theorem pair_route_length (d e:Lift) (σ τ ρ:Order) :
    (coverRoute (d+e) ρ).length ≤ (coverRoute d σ++coverRoute e τ).length := by
  simp only [List.length_append,coverRoute_length,liftLength]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact Int.natAbs_add_le _ _

end
end XuGap.OriginalActualNativeCoverRoutes948
#print axioms XuGap.OriginalActualNativeCoverRoutes948.coverRoute_length
#print axioms XuGap.OriginalActualNativeCoverRoutes948.coverRoute_net
#print axioms XuGap.OriginalActualNativeCoverRoutes948.pair_sameLift
#print axioms XuGap.OriginalActualNativeCoverRoutes948.pair_route_length
