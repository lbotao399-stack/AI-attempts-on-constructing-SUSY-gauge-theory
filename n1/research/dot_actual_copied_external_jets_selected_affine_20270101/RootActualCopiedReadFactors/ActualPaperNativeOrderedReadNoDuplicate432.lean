import ActualPaperNativeOrderedReplicaPathCrossingPrice432

/-! Literal monotone signed ordered path. A stored fine link occurs at
most once when each individual axis block has length at most the
fine period. Distinct FrameOrder blocks have distinct link axes.
This is not a claim for concatenated based-pair paths. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaStraight851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n:ℕ}[NeZero n]

private theorem actualPaperStraightIndexInjective432(x:Site n)(j:Fin 4)
    (k l:ℕ)(hk:k<n)(hl:l<n)(he:straightEnd x j k=straightEnd x j l):k=l:=by
  have hh:=congrArg (fun y:Site n=>coord y j) he
  rw [straightEndCoord,straightEndCoord] at hh
  simp only [if_pos rfl] at hh
  have hfin:Fin.ofNat n k=Fin.ofNat n l:=add_left_cancel hh
  have hp:=congrArg Fin.val hfin
  simpa [Fin.val_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl] using hp

theorem actualPaperAxisStoredReadNodup432(x:Site n)(j:Fin 4)(d:ℤ)
    (hd:d.natAbs≤n):(actualRouteReads x (axisRoute j d)).Nodup:=by
  unfold axisRoute
  split
  · rw [actualPaperNegativeAxisReads432]
    apply List.Nodup.map_on _ List.nodup_range
    intro k hk l hl he
    have hk':k<d.natAbs:=List.mem_range.mp hk
    have hl':l<d.natAbs:=List.mem_range.mp hl
    have he':retreat (actualPaperNegativeAxisEnd432 x j k) j=
      retreat (actualPaperNegativeAxisEnd432 x j l) j:=congrArg Prod.fst he
    rw [actualPaperNegativeAxisLowerReverse432 x j d.natAbs k hk',
      actualPaperNegativeAxisLowerReverse432 x j d.natAbs l hl'] at he'
    have h:=actualPaperStraightIndexInjective432
      (actualPaperNegativeAxisEnd432 x j d.natAbs) j
      (d.natAbs-1-k) (d.natAbs-1-l) (by omega) (by omega) he'
    omega
  · rw [actualPaperPositiveAxisReads432]
    apply List.Nodup.map_on _ List.nodup_range
    intro k hk l hl he
    exact actualPaperStraightIndexInjective432 x j k l
      (lt_of_lt_of_le (List.mem_range.mp hk) hd)
      (lt_of_lt_of_le (List.mem_range.mp hl) hd) (congrArg Prod.fst he)

theorem actualPaperAxisStoredReadDirection432(x:Site n)(j:Fin 4)(d:ℤ)
    (e:Link n)(he:e∈actualRouteReads x (axisRoute j d)):e.2=j:=by
  unfold axisRoute at he
  split at he
  · rw [actualPaperNegativeAxisReads432] at he
    obtain ⟨k,hk,hh⟩:=List.mem_map.mp he
    exact (congrArg Prod.snd hh).symm
  · rw [actualPaperPositiveAxisReads432] at he
    obtain ⟨k,hk,hh⟩:=List.mem_map.mp he
    exact (congrArg Prod.snd hh).symm

theorem actualPaperDistinctAxisReadsDisjoint432(x y:Site n)
    (j k:Fin 4)(d e:ℤ)(hjk:j≠k):
    List.Disjoint (actualRouteReads x (axisRoute j d))
      (actualRouteReads y (axisRoute k e)):=by
  intro f hf hg
  exact hjk ((actualPaperAxisStoredReadDirection432 x j d f hf).symm.trans
    (actualPaperAxisStoredReadDirection432 y k e f hg))

theorem actualPaperOrderedStoredReadsNodup432
    (x:Site n)(σ:FrameOrder)(d:LiftVector)(h:∀i,(d i).natAbs≤n):
    (actualRouteReads x (actualOrderedLiftRoute σ d)).Nodup:=by
  let p0:=axisRoute (σ 0) (d (σ 0))
  let p1:=axisRoute (σ 1) (d (σ 1))
  let p2:=axisRoute (σ 2) (d (σ 2))
  let p3:=axisRoute (σ 3) (d (σ 3))
  let x1:=endSigned x p0
  let x2:=endSigned x1 p1
  let x3:=endSigned x2 p2
  let l0:=actualRouteReads x p0
  let l1:=actualRouteReads x1 p1
  let l2:=actualRouteReads x2 p2
  let l3:=actualRouteReads x3 p3
  have h0:l0.Nodup:=actualPaperAxisStoredReadNodup432 x _ _ (h _)
  have h1:l1.Nodup:=actualPaperAxisStoredReadNodup432 x1 _ _ (h _)
  have h2:l2.Nodup:=actualPaperAxisStoredReadNodup432 x2 _ _ (h _)
  have h3:l3.Nodup:=actualPaperAxisStoredReadNodup432 x3 _ _ (h _)
  have h01:List.Disjoint l0 l1:=actualPaperDistinctAxisReadsDisjoint432 x x1 _ _ _ _ (fun e=>by have :=σ.injective e; omega)
  have h02:List.Disjoint l0 l2:=actualPaperDistinctAxisReadsDisjoint432 x x2 _ _ _ _ (fun e=>by have :=σ.injective e; omega)
  have h03:List.Disjoint l0 l3:=actualPaperDistinctAxisReadsDisjoint432 x x3 _ _ _ _ (fun e=>by have :=σ.injective e; omega)
  have h12:List.Disjoint l1 l2:=actualPaperDistinctAxisReadsDisjoint432 x1 x2 _ _ _ _ (fun e=>by have :=σ.injective e; omega)
  have h13:List.Disjoint l1 l3:=actualPaperDistinctAxisReadsDisjoint432 x1 x3 _ _ _ _ (fun e=>by have :=σ.injective e; omega)
  have h23:List.Disjoint l2 l3:=actualPaperDistinctAxisReadsDisjoint432 x2 x3 _ _ _ _ (fun e=>by have :=σ.injective e; omega)
  have he:actualRouteReads x (actualOrderedLiftRoute σ d)=l0++l1++l2++l3:=by
    unfold actualOrderedLiftRoute
    simp [routeReads_append,endSigned_append,x1,x2,x3,l0,l1,l2,l3,p0,p1,p2,p3]
  rw [he]
  simp only [List.nodup_append',List.disjoint_append_left]
  exact ⟨⟨⟨h0,h1,h01⟩,h2,h02,h12⟩,h3,⟨h03,h13⟩,h23⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperAxisStoredReadNodup432
#print axioms Step17Source.Occupied.Marked.actualPaperOrderedStoredReadsNodup432
