import Step05ActualNativePhysicalJetRootMass432
import Step05ActualNativeSignedPathEnergyGeneric432

/-! Every fixed ordered physical read occurrence is a translated
native site (negative reads pay the predecessor). Pinning one
external stored link can therefore retain at most the number of
true path+face occurrences as possible roots. Repeated labels
remain numbered for the upper count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem rawTopNativeOrderedReadLinksAppend432(x:Site n)(p q:List Step):
    rawTopNativeOrderedReadLinks432 x (p++q)=
      rawTopNativeOrderedReadLinks432 x p++rawTopNativeOrderedReadLinks432 (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [List.cons_append,rawTopNativeOrderedReadLinks432,endSigned]
    rw [ih]

theorem rawTopNativeOrderedReadIndexInjective432(p:List Step)(i:Fin p.length):
    Function.Injective (fun x:Site n=>
      (rawTopNativeOrderedReadLinks432 x p)[(i:ℕ)]'(by rw [rawTopNativeOrderedReadLinksLength432];exact i.isLt)):=by
  induction p with
  | nil=>exact (Fin.elim0 i)
  | cons s p ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · intro x y h
      change rawTopNativeStoredRead432 x s=rawTopNativeStoredRead432 y s at h
      cases s with
      | inl j=>exact congrArg Prod.fst h
      | inr j=>
        have hh:=congrArg (fun l:Link n=>advance l.1 j) h
        simpa [rawTopNativeStoredRead432,advance_retreat] using hh
    · intro x y h
      change (rawTopNativeOrderedReadLinks432 (stepEnd x s) p)[(j:ℕ)]'_= 
        (rawTopNativeOrderedReadLinks432 (stepEnd y s) p)[(j:ℕ)]'_ at h
      have hs:stepEnd x s=stepEnd y s:=ih j h
      cases s with
      | inl a=>simpa [stepEnd,retreat_advance] using congrArg (fun z=>retreat z a) hs
      | inr a=>simpa [stepEnd,advance_retreat] using congrArg (fun z=>advance z a) hs

theorem rawTopNativePhysicalPinnedRootCount432(p:List Step)(l:Link n):
    ((Finset.univ:Finset (Site n)).filter (fun x=>l∈rawTopNativeOrderedReadLinks432 x p)).card≤p.length:=by
  classical
  let V:Finset (Site n):=Finset.univ.filter (fun x=>l∈rawTopNativeOrderedReadLinks432 x p)
  have hPick(x:↥V):∃i:Fin p.length,
      (rawTopNativeOrderedReadLinks432 x.val p)[(i:ℕ)]'(by rw [rawTopNativeOrderedReadLinksLength432];exact i.isLt)=l:=by
    have hx: l∈rawTopNativeOrderedReadLinks432 x.val p:=(Finset.mem_filter.mp x.property).2
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hx
    let j:Fin p.length:=⟨i.val,by rw [←rawTopNativeOrderedReadLinksLength432 x.val p];exact i.isLt⟩
    exact ⟨j,hi⟩
  choose a ha using hPick
  have hI:Function.Injective a:=by
    intro x y h
    apply Subtype.ext
    have hh:=ha y
    rw [←h] at hh
    exact rawTopNativeOrderedReadIndexInjective432 p (a x) ((ha x).trans hh.symm)
  have hh:=Fintype.card_le_of_injective a hI
  rw [Fintype.card_coe,Fintype.card_fin] at hh
  exact hh

theorem rawTopNativeCovPinnedRootCount432(p:List Step)(i j:Fin 4)(l:Link n):
    ((Finset.univ:Finset (Site n)).filter (fun x=>l∈rawTopNativeCovReadLinks432 x p i j)).card≤p.length+4:=by
  have h:∀x:Site n,rawTopNativeCovReadLinks432 x p i j=
      rawTopNativeOrderedReadLinks432 x (p++rawTopPhysicalFaceRoute432 i j):=by
    intro x
    unfold rawTopNativeCovReadLinks432
    rw [rawTopNativeOrderedReadLinksAppend432]
  simpa [h,rawTopPhysicalFaceRoute432] using rawTopNativePhysicalPinnedRootCount432 (p++rawTopPhysicalFaceRoute432 i j) l

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOrderedReadIndexInjective432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCovPinnedRootCount432
