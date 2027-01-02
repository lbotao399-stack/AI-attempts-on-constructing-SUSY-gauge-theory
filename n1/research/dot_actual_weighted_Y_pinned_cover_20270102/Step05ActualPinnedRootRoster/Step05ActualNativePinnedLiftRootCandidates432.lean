import Step05ActualNativeLiftedDescriptorTranslate432
import Step05ActualNativePhysicalJetPinnedRoots432

/-! Exact finite root roster from the original pinned stored occurrence.
A root is represented once even if several ordered word occurrences hit
the same pin; the underlying polarized coefficient keeps all occurrences. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def rawTopNativeLiftedPinnedRoots432 (l:LiftVector×Fin 4)(p:List Step)(i j:Fin 4):Finset LiftVector:=
  ((rawTopNativeLiftedCovDescriptors432 0 p i j).filter (fun d=>d.1.2=l.2)).toFinset.image
    (fun d=>l.1-d.1.1)

theorem rawTopNativePeriodizedOrderedReadLinks432(x:LiftVector)(p:List Step):
    (rawTopNativeLiftedPathDescriptors432 x p).map
      (fun d=>(rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1)=
      rawTopNativeOrderedReadLinks432 (rawTopNativePeriodizeLiftSite432 (n:=n) x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativeLiftedPathDescriptors432,List.map_cons,rawTopNativeOrderedReadLinks432]
    rw [ih,rawTopNativePeriodizedStepEnd432]
    congr 1
    have h:=congrArg Prod.fst (rawTopNativePeriodizedStepDescriptor432 (n:=n) x s)
    cases s <;> exact h

theorem rawTopNativePeriodizedCovReadLinks432(x:LiftVector)(p:List Step)(i j:Fin 4):
    (rawTopNativeLiftedCovDescriptors432 x p i j).map
      (fun d=>(rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1)=
      rawTopNativeCovReadLinks432 (rawTopNativePeriodizeLiftSite432 (n:=n) x) p i j:=by
  unfold rawTopNativeLiftedCovDescriptors432 rawTopNativeCovReadLinks432
  rw [List.map_append,rawTopNativePeriodizedOrderedReadLinks432,
    rawTopNativePeriodizedOrderedReadLinks432,rawTopNativePeriodizedPathEnd432]

theorem rawTopNativePinnedPeriodizedRoster432(l:LiftVector×Fin 4)(p:List Step)(i j:Fin 4):
    ((rawTopNativeLiftedPinnedRoots432 l p i j).image
      (rawTopNativePeriodizeLiftSite432 (n:=n)))=
    (Finset.univ.filter (fun x:Site n=>
      (rawTopNativePeriodizeLiftSite432 (n:=n) l.1,l.2)∈rawTopNativeCovReadLinks432 x p i j)):=by
  classical
  ext x
  simp only [rawTopNativeLiftedPinnedRoots432,Finset.mem_image,List.mem_toFinset,
    List.mem_filter,decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,⟨d,⟨hd,ha⟩,rfl⟩,rfl⟩
    rw [←rawTopNativePeriodizedCovReadLinks432]
    apply List.mem_map.mpr
    refine ⟨rawTopNativeLiftedDescriptorTranslate432 (l.1-d.1.1) d,?_,?_⟩
    · have hTranslate:rawTopNativeLiftedCovDescriptors432 (l.1-d.1.1) p i j=
          (rawTopNativeLiftedCovDescriptors432 0 p i j).map (rawTopNativeLiftedDescriptorTranslate432 (l.1-d.1.1)):=by
        simpa only [add_zero] using rawTopNativeLiftedCovDescriptorsTranslate432 (l.1-d.1.1) 0 p i j
      rw [hTranslate]
      exact List.mem_map.mpr ⟨d,hd,rfl⟩
    · change (rawTopNativePeriodizeLiftSite432 (n:=n) (l.1-d.1.1+d.1.1),d.1.2) = _
      rw [sub_add_cancel]
      exact Prod.ext rfl ha
  · intro hx
    let z:LiftVector:=fun a=>(actualA0OriginalNativeSiteCoord432 x a).val
    have hz:rawTopNativePeriodizeLiftSite432 (n:=n) z=x:=by
      unfold rawTopNativePeriodizeLiftSite432
      have h:(fun a=>(z a:ZMod n))=actualA0OriginalNativeSiteCoord432 x:=by
        funext a
        simp [z]
      rw [h,actualA0OriginalNativeSiteCoordInv432]
    rw [←hz,←rawTopNativePeriodizedCovReadLinks432,←add_zero z,
      rawTopNativeLiftedCovDescriptorsTranslate432,List.map_map] at hx
    obtain ⟨d,hd,he⟩:=List.mem_map.mp hx
    change (rawTopNativePeriodizeLiftSite432 (n:=n) (z+d.1.1),d.1.2)=
      (rawTopNativePeriodizeLiftSite432 (n:=n) l.1,l.2) at he
    have ha:d.1.2=l.2:=congrArg (fun v:Link n=>v.2) he
    have hs:rawTopNativePeriodizeLiftSite432 (n:=n) (z+d.1.1)=
      rawTopNativePeriodizeLiftSite432 (n:=n) l.1:=congrArg Prod.fst he
    refine ⟨l.1-d.1.1,⟨d,⟨hd,ha⟩,rfl⟩,?_⟩
    rw [←hz]
    have hc:actualA0OriginalNativeSiteCoord432 (rawTopNativePeriodizeLiftSite432 (n:=n) (l.1-d.1.1))=
      actualA0OriginalNativeSiteCoord432 (rawTopNativePeriodizeLiftSite432 (n:=n) z):=by
      funext a
      have hh:=congrArg (fun u=>actualA0OriginalNativeSiteCoord432 u a) hs
      simp only [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432,
        Pi.add_apply,Int.cast_add] at hh
      simp only [rawTopNativePeriodizeLiftSite432,actualA0OriginalNativeCoordSite432,
        Pi.sub_apply,Int.cast_sub]
      exact (sub_eq_iff_eq_add.mpr hh.symm)
    simpa only [actualA0OriginalNativeSiteCoordInv432] using congrArg actualA0OriginalNativeSiteOfCoord432 hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPeriodizedRoster432
