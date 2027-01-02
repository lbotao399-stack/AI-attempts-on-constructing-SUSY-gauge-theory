import ActualNativePhysicalBareSmoothStrengthenedJetBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {m:ℕ}[NeZero m]{Read:Type}
theorem actualNativePhysicalBandTransportStrengthenedJetTransfer432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (B C:ℝ)(hB:0<B)(hC:0<C)(cut:NativeSite m)(rm:Link m→List Read)
    (stride:ℕ)(hs:0<stride)(a ν:ℝ)(hν:0≤ν)
    (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=toNativeSite e.1)(b:ActualNativeJetTriple432):
    let A:=actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a
    let A':=actualOldNativeBandTransport432 F (fun _=>1) cut rm stride (a+ν)
    let P:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a
    let Q:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride (a+ν)
    let R:=actualNativePhysicalBandTransportReach432 F (fun _=>1) cut rm stride hs a r hR
    let ℓ:=fun i j p=>(R.len i j p:ℝ)
    ActualNativePathJetBudgetTriple432 A' Q b→
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) b:=by
  intro A A' P Q R ℓ hQ
  have hAB:actualNativeStrengthenedWeight432 A ℓ ν=A':=
    actualNativePhysicalBandTransportReachRate432 F (fun _=>1) cut rm stride hs a ν r hR
  apply actualNativeStrengthenedLeafJetBudget432 A A' P Q ℓ ν hAB _ hQ
  intro i j p c d
  have hk:cast (congrArg (fun C=>C.Path i j) hAB) p=p:=by
    change cast (_:ActualOldNativeBandPath432=ActualOldNativeBandPath432) p=p
    rfl
  dsimp only
  rw [hk]
  exact actualNativePhysicalBandTransportJetEnvelopeRateMono432 F B C hB hC cut rm stride a ν hν i j p c d

theorem actualNativePhysicalBandErrorStrengthenedJetTransfer432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (B C:ℝ)(hB:0<B)(hC:0<C)(cut:NativeSite m)(η K:ℝ)(hη:0<η)(hK:0<K)(rm:Link m→List Read)
    (stride:ℕ)(hs:0<stride)(a ν:ℝ)
    (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=toNativeSite e.1)(b:ActualNativeJetTriple432):
    let A:=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a
    let A':=actualOldNativeBandError432 F (fun _=>1) cut η K rm stride (a+ν)
    let P:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
    let Q:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride (a+ν)
    let R:=actualNativePhysicalBandErrorReach432 F (fun _=>1) cut η K rm stride hs a r hR
    let ℓ:=fun i j p=>(R.len i j p:ℝ)
    ActualNativePathJetBudgetTriple432 A' Q b→
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) b:=by
  intro A A' P Q R ℓ hQ
  have hAB:actualNativeStrengthenedWeight432 A ℓ ν=A':=
    actualNativePhysicalBandErrorReachRate432 F (fun _=>1) cut η K rm stride hs a ν r hR
  apply actualNativeStrengthenedLeafJetBudget432 A A' P Q ℓ ν hAB _ hQ
  intro i j p c d
  have h:=actualNativePhysicalBandErrorJetEnvelopeRate432 F B C hB hC cut η K hη hK rm stride a ν i j p c d
  have hk:cast (congrArg (fun C=>C.Path i j) hAB) p=p:=by
    change cast (_:(ActualOldNativeTwoBandPaths432×Fin 4)=(ActualOldNativeTwoBandPaths432×Fin 4)) p=p
    rfl
  dsimp only
  rw [hk]
  exact ⟨le_of_eq h.1,le_of_eq h.2.1,le_of_eq h.2.2⟩

theorem actualNativePhysicalBandStrengthenedJetBudgetBeforeL432:
    ∃(w B C:ℝ),∃hw:0<w,∃hB:0<B,∃hC:0<C,∃Budget:ℝ≥0∞,Budget<∞∧
      (∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤1→‖u‖≤1→
        ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
        ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C) ∧
      ∀K:ℝ,∀hK:0<K,∃η:ℝ,∃hη:0<η,
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a ν:ℝ,0≤ν→0≤a+ν→2*(a+ν)*L≤w/2→
      ∀{m:ℕ}[NeZero m]{Read:Type}(cut:NativeSite m)(rm:Link m→List Read)
      (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=toNativeSite e.1),
      let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
      let H:=actualOldNativeBandTransport432 F (fun _=>1) cut rm L a
      let E:=actualOldNativeBandError432 F (fun _=>1) cut η K rm L a
      let h:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm L a
      let e:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm L a
      let RH:=actualNativePhysicalBandTransportReach432 F (fun _=>1) cut rm L hL a r hR
      let RE:=actualNativePhysicalBandErrorReach432 F (fun _=>1) cut η K rm L hL a r hR
      let ℓH:=fun i j p=>(RH.len i j p:ℝ)
      let ℓE:=fun i j p=>(RE.len i j p:ℝ)
      ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 H ℓH ν)
        (actualNativeStrengthenedCommonEnvelope432 H h ℓH ν) (Budget,Budget,Budget) ∧
      ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 E ℓE ν)
        (actualNativeStrengthenedCommonEnvelope432 E e ℓE ν) (1/4,Budget,Budget):=by
  obtain ⟨w,B,C,hw,hB,hC,Budget,hfin,hFrame,hAll⟩:=actualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432
  refine ⟨w,B,C,hw,hB,hC,Budget,hfin,hFrame,?_⟩
  intro K hK
  obtain ⟨η,hη,hAll'⟩:=hAll K hK
  refine ⟨η,hη,?_⟩
  intro L hL ho h3 a ν hν ha hw' m _ Read cut rm r hR
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  obtain ⟨h0,h1,h2,e0,e1,e2⟩:=hAll' L hL ho h3 (a+ν) ha hw' cut rm
  exact ⟨actualNativePhysicalBandTransportStrengthenedJetTransfer432 F B C hB hC cut rm L hL a ν hν r hR (Budget,Budget,Budget) ⟨h0,h1,h2⟩,
    actualNativePhysicalBandErrorStrengthenedJetTransfer432 F B C hB hC cut η K hη hK rm L hL a ν r hR (1/4,Budget,Budget) ⟨e0,e1,e2⟩⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandStrengthenedJetBudgetBeforeL432
