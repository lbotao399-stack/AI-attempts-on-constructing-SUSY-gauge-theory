import Step05ActualNativeLaurentPriorLinkTensor432
import Step05ActualNativeLaurentCoupledWeighted432
import Step05ActualNativeOriginalDirectChildRebound432
import Step05ActualNativePriorBankDerivativeRadial432

/-! Actual original universal link cover -> coupled curvature bank
weighted summability. Literal numbered axes/colors, actual canonical
integer relative routes and original C3/C4 coupled Laurent lifts;
no finite mesh fit or arbitrary bank callback. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem rawTopNativeActualC3LiftedPriorWeighted432(K:RawTopOriginalC3LinkCover432)(η:ℝ)(hη:0<η)
    (hK:∀a:Fin 3→Fin 4,∀c:Fin 3→Fin 3,Summable (fun z=>rawTopNativeLaurentWeight432 η (rawTopNativeLaurentCoordEquiv432 2 z)*|K z a c|)):
    ∃u:ℝ,0<u∧rawTopActualC3PriorWeighted432 (rawTopOriginalC3Lifted432 K) u:=by
  classical
  have h(c:Fin 3→Fin 3):rawTopNativeLaurentTensorAdmits432 (actualStationaryC3CoupledLaurentLift432 (rawTopOriginalC3LinkTensor432 K c)):=
    rawTopNativeActualC3CoupledLaurentWeighted432 _ ⟨η,hη,rawTopNativeActualC3LinkTensorWeighted432 K η hK c⟩
  let e:=fun c=>Classical.choose (h c)
  have ep(c):0<e c:=(Classical.choose_spec (h c)).1
  let u:=Finset.univ.inf' Finset.univ_nonempty e
  have hu:0<u:=(Finset.lt_inf'_iff _).2 (fun c _=>ep c)
  refine ⟨u,hu,?_⟩
  intro p
  have huE:u≤e p.2:=Finset.inf'_le e (Finset.mem_univ p.2)
  have hw:=rawTopNativeLaurentTensorShrink432 _ (e p.2) u huE (Classical.choose_spec (h p.2)).2
  have hs:Summable (fun z:Fin 2→LiftVector=>rawTopNativeLaurentWeight432 u (rawTopNativeLaurentCoordEquiv432 2 z)*
      |rawTopOriginalC3Lifted432 K z p.1 p.2|):=
    (hw (fun j=>(p.1 j).val)).comp_injective (rawTopNativeLaurentCoordEquiv432 2).injective
  have he(z:Fin 2→LiftVector):|rawTopOriginalC3Lifted432 K z p.1 p.2| *Real.exp (u*(rawTopActualC3RouteLength432 z+4:ℕ))=
      Real.exp (4*u)*(rawTopNativeLaurentWeight432 u (rawTopNativeLaurentCoordEquiv432 2 z)*
        |rawTopOriginalC3Lifted432 K z p.1 p.2|):=by
    rw [rawTopNativeActualC3RouteLengthLaurent432,Nat.cast_add,Nat.cast_ofNat]
    unfold rawTopNativeLaurentWeight432
    rw [mul_add,Real.exp_add]
    ring_nf
  simp_rw [he]
  exact hs.mul_left _

theorem rawTopNativeActualC4LiftedPriorWeighted432(K:RawTopOriginalC4LinkCover432)(η:ℝ)(hη:0<η)
    (hK:∀a:Fin 4→Fin 4,∀c:Fin 4→Fin 3,Summable (fun z=>rawTopNativeLaurentWeight432 η (rawTopNativeLaurentCoordEquiv432 3 z)*|K z a c|)):
    ∃u:ℝ,0<u∧rawTopActualC4PriorWeighted432 (rawTopOriginalC4Lifted432 K) u:=by
  classical
  have h(c:Fin 4→Fin 3):rawTopNativeLaurentTensorAdmits432 (actualStationaryC4CoupledLaurentLift432 (rawTopOriginalC4LinkTensor432 K c)):=
    rawTopNativeActualC4CoupledLaurentWeighted432 _ ⟨η,hη,rawTopNativeActualC4LinkTensorWeighted432 K η hK c⟩
  let e:=fun c=>Classical.choose (h c)
  have ep(c):0<e c:=(Classical.choose_spec (h c)).1
  let u:=Finset.univ.inf' Finset.univ_nonempty e
  have hu:0<u:=(Finset.lt_inf'_iff _).2 (fun c _=>ep c)
  refine ⟨u,hu,?_⟩
  intro p
  have huE:u≤e p.2:=Finset.inf'_le e (Finset.mem_univ p.2)
  have hw:=rawTopNativeLaurentTensorShrink432 _ (e p.2) u huE (Classical.choose_spec (h p.2)).2
  have hs:Summable (fun z:Fin 3→LiftVector=>rawTopNativeLaurentWeight432 u (rawTopNativeLaurentCoordEquiv432 3 z)*
      |rawTopOriginalC4Lifted432 K z p.1 p.2|):=
    (hw (fun j=>(p.1 j).val)).comp_injective (rawTopNativeLaurentCoordEquiv432 3).injective
  have he(z:Fin 3→LiftVector):|rawTopOriginalC4Lifted432 K z p.1 p.2| *Real.exp (u*(rawTopActualC4RouteLength432 z+6:ℕ))=
      Real.exp (6*u)*(rawTopNativeLaurentWeight432 u (rawTopNativeLaurentCoordEquiv432 3 z)*
        |rawTopOriginalC4Lifted432 K z p.1 p.2|):=by
    rw [rawTopNativeActualC4RouteLengthLaurent432,Nat.cast_add,Nat.cast_ofNat]
    unfold rawTopNativeLaurentWeight432
    rw [mul_add,Real.exp_add]
    ring_nf
  simp_rw [he]
  exact hs.mul_left _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3LiftedPriorWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4LiftedPriorWeighted432
