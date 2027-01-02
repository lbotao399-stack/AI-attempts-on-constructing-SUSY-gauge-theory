import Step05ActualNativeWeightedPinnedCoverEventually432
import Step05ActualNativeLaurentCoupledPriorBankWeighted432

/-! Exact physical numbered anchored coefficient limits populate the
literal original link covers and then the original coupled Laurent
prior banks. The remaining physical pointwise limit is explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Filter
open scoped BigOperators Topology

theorem rawTopNativeAnchoredLinkWeighted432(k:ℕ)(ρ B:ℝ)(hρ:0<ρ)
    (F:Fin 4→Fin 3→∀n:ℕ,(Fin k→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (K:Fin 4→Fin 3→(Fin k→RawTopNativeLiftedJetSlot432)→ℝ)
    (hF:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin k→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F i c n q|≤B)
    (hLim:∀i c z,Tendsto (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      F i c n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z)) atTop (𝓝 (K i c z)))
    (a:Fin (k+1)→Fin 4)(c:Fin (k+1)→Fin 3):
    Summable (fun z:Fin k→LiftVector=>rawTopNativeLaurentWeight432 (ρ/4) (rawTopNativeLaurentCoordEquiv432 k z)*
      |K (a (Fin.last k)) (c (Fin.last k)) (fun i=>((z i,a i.castSucc),c i.castSucc))|):=by
  let q:(Fin k→LiftVector)→(Fin k→RawTopNativeLiftedJetSlot432):=fun z i=>((z i,a i.castSucc),c i.castSucc)
  have hq:Function.Injective q:=by
    intro u v h
    funext i
    exact congrArg (fun t:Fin k→RawTopNativeLiftedJetSlot432=>(t i).1.1) h
  have hW:=(rawTopNativeWeightedPinnedCoverEventually432 ρ B hρ (F (a (Fin.last k)) (c (Fin.last k)))
    (K (a (Fin.last k)) (c (Fin.last k))) (hF _ _) (hLim _ _)).1.comp_injective hq
  have he(z:Fin k→LiftVector):rawTopNativeLiftedRelativeLength432 (q z)=
      (rawTopNativeLaurentLength432 (rawTopNativeLaurentCoordEquiv432 k z):ℝ):=by
    unfold rawTopNativeLiftedRelativeLength432 rawTopNativeLaurentLength432
    simp [q,rawTopNativeLaurentCoordEquiv432,Fintype.sum_prod_type,Nat.cast_sum]
  simpa only [Function.comp_def,he,rawTopNativeLaurentWeight432,q] using hW

theorem rawTopNativeAnchoredC3PriorWeighted432(ρ B:ℝ)(hρ:0<ρ)
    (F:Fin 4→Fin 3→∀n:ℕ,(Fin 2→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (K:Fin 4→Fin 3→(Fin 2→RawTopNativeLiftedJetSlot432)→ℝ)
    (hF:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin 2→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F i c n q|≤B)
    (hLim:∀i c z,Tendsto (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      F i c n (rawTopNativePeriodizedNumberedLabels432 2 (n+1) z)) atTop (𝓝 (K i c z))):
    let K3:RawTopOriginalC3LinkCover432:=fun z a c=>K (a 2) (c 2) (fun i=>((z i,a i.castSucc),c i.castSucc))
    ∃u:ℝ,0<u∧rawTopActualC3PriorWeighted432 (rawTopOriginalC3Lifted432 K3) u:=by
  intro K3
  exact rawTopNativeActualC3LiftedPriorWeighted432 K3 (ρ/4) (by positivity)
    (fun a c=>rawTopNativeAnchoredLinkWeighted432 2 ρ B hρ F K hF hLim a c)

theorem rawTopNativeAnchoredC4PriorWeighted432(ρ B:ℝ)(hρ:0<ρ)
    (F:Fin 4→Fin 3→∀n:ℕ,(Fin 3→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (K:Fin 4→Fin 3→(Fin 3→RawTopNativeLiftedJetSlot432)→ℝ)
    (hF:∀i c,∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin 3→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F i c n q|≤B)
    (hLim:∀i c z,Tendsto (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      F i c n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) z)) atTop (𝓝 (K i c z))):
    let K4:RawTopOriginalC4LinkCover432:=fun z a c=>K (a 3) (c 3) (fun i=>((z i,a i.castSucc),c i.castSucc))
    ∃u:ℝ,0<u∧rawTopActualC4PriorWeighted432 (rawTopOriginalC4Lifted432 K4) u:=by
  intro K4
  exact rawTopNativeActualC4LiftedPriorWeighted432 K4 (ρ/4) (by positivity)
    (fun a c=>rawTopNativeAnchoredLinkWeighted432 3 ρ B hρ F K hF hLim a c)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeAnchoredLinkWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeAnchoredC3PriorWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeAnchoredC4PriorWeighted432
