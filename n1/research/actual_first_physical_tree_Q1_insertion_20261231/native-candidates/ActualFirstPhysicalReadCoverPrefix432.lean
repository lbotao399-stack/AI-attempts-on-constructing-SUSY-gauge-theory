import ActualFirstPhysicalCoverRectangle432

/-! Actual physical stored read prefixes and their literal hard-two
lift. Every read start lies on a true prefix including predecessor
for a negative step; doubling each signed MID step preserves odd
hard root and exact path order, including reversed half pair. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
variable {K N:ℕ+}

/-- The actual stored read start of any physical ordered path is
reached by a prefix of length no greater than the true path length.
A negative read uses its one-step predecessor, not initial site. -/
theorem actualPhysicalReadPrefix432 (root:Paper.Lattice K)(p:List Step)
    (e:Paper.Lattice K×Fin 4)(he:e∈actualOccupiedPaperReadList root p):
    ∃q:List Step,q.length≤p.length ∧ actualOccupiedPaperRouteEnd root q=e.1:=by
  induction p generalizing root with
  | nil=>simp [actualOccupiedPaperReadList] at he
  | cons s p ih=>
    simp only [actualOccupiedPaperReadList,List.mem_cons] at he
    rcases he with h|he
    · subst e
      cases s with
      | inl j=>exact ⟨[],by simp, rfl⟩
      | inr j=>exact ⟨[.inr j],by simp,rfl⟩
    · obtain ⟨q,hq,hend⟩:=ih (actualOccupiedPaperEnd root s) he
      exact ⟨s::q,by simpa using Nat.succ_le_succ hq,hend⟩

/-- Both endpoints of each actual positive stored read have literal
cover lifts bounded by path length+1. This supplies inner rectangle
membership, not a new physical dependency graph. -/
theorem actualPhysicalReadCoverLifts432 (root:Paper.Lattice K)(p:List Step)
    (e:Paper.Lattice K×Fin 4)(he:e∈actualOccupiedPaperReadList root p)
    (R:ℕ)(hR:p.length+1≤R):
    ∃d d':ActualPhysicalCoverRectLift432 R,
      actualPhysicalCoverPoint432 root d.val=e.1 ∧
      d'.val=fun μ=>d.val μ+actualSignedStepLift432 (.inl e.2) μ:=by
  obtain ⟨q,hq,hend⟩:=actualPhysicalReadPrefix432 root p e he
  have hd:∀μ,|signedNet q μ|≤(R:ℤ):=fun μ=>(actualSignedNet_abs_le_length432 q μ).trans
    (by exact_mod_cast (hq.trans (Nat.le_trans (Nat.le_succ _) hR)))
  let d:ActualPhysicalCoverRectLift432 R:=⟨signedNet q,hd⟩
  have hd':∀μ,|signedNet q μ+actualSignedStepLift432 (.inl e.2) μ|≤(R:ℤ):=by
    intro μ
    have hs:|actualSignedStepLift432 (.inl e.2) μ|≤(1:ℤ):=by
      by_cases h:μ=e.2 <;> simp [actualSignedStepLift432,Pi.single_apply,h]
    exact (abs_add_le _ _).trans ((add_le_add (actualSignedNet_abs_le_length432 q μ) hs).trans
      (by exact_mod_cast (Nat.succ_le_succ hq).trans hR))
  refine ⟨d,⟨fun μ=>d.val μ+actualSignedStepLift432 (.inl e.2) μ,hd'⟩,?_,rfl⟩
  change actualPhysicalCoverPoint432 root (signedNet q)=e.1
  rw [←actualPhysicalRouteEndCover432,hend]

/-- A single actual MID step corresponds to two identical signed
hard steps at the odd-root embedding. Reverse automatically
traverses the stored half-links in inverse order. -/
theorem actualHardFineSiteStep432 (x:Paper.Lattice N)(s:Step):
    Paper.fineSite (actualOccupiedPaperEnd x s)=
      actualOccupiedPaperEnd (actualOccupiedPaperEnd (Paper.fineSite x) s) s:=by
  rcases s with j|j
  · exact Paper.site_twice x j
  · have h:=Paper.site_twice (x-Paper.unitStep j) j
    rw [sub_add_cancel] at h
    change Paper.fineSite (x-Paper.unitStep j)=
      Paper.fineSite x-Paper.unitStep j-Paper.unitStep j
    rw [h]
    abel

def actualHardLiftRoute432 (p:List Step):List Step:=p.flatMap (fun s=>[s,s])

theorem actualHardLiftRouteLength432 (p:List Step):
    (actualHardLiftRoute432 p).length=2*p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [actualHardLiftRoute432,List.flatMap_cons,ih,Nat.mul_succ] <;> omega

theorem actualHardFineSiteRoute432 (x:Paper.Lattice N)(p:List Step):
    Paper.fineSite (actualOccupiedPaperRouteEnd x p)=
      actualOccupiedPaperRouteEnd (Paper.fineSite x) (actualHardLiftRoute432 p):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualHardLiftRoute432,List.flatMap_cons,List.cons_append,List.nil_append,
      actualOccupiedPaperRouteEnd]
    rw [ih,actualHardFineSiteStep432]
    rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalReadPrefix432
#print axioms Step17Source.Occupied.Marked.actualPhysicalReadCoverLifts432
#print axioms Step17Source.Occupied.Marked.actualHardFineSiteRoute432
