import Step05ActualNativeFineRowPhysicalLimits432

/-! Exact unsigned original bare F/E cubic and quartic rooted physical
coefficients converge at every fixed lifted site/numbered mark. True
row limits, numbered concatenations and the original Wilson quartic
color roster are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Filter
set_option maxHeartbeats 4000000

theorem rawTopNativeRealCauchyConst432(c:ℝ):CauchySeq (fun _:ℕ=>c):=cauchySeq_const c

theorem rawTopNativeRealCauchyMul432(f g:ℕ→ℝ)(hf:CauchySeq f)(hg:CauchySeq g):CauchySeq (fun n=>f n*g n):=
  (hf.tendsto_limUnder.mul hg.tendsto_limUnder).cauchySeq

theorem rawTopNativeRealCauchyAdd432(f g:ℕ→ℝ)(hf:CauchySeq f)(hg:CauchySeq g):CauchySeq (fun n=>f n+g n):=
  (hf.tendsto_limUnder.add hg.tendsto_limUnder).cauchySeq

theorem rawTopNativeRealCauchyFiniteSum432{J:Type}[Fintype J](f:J→ℕ→ℝ)(h:∀j,CauchySeq (f j)):CauchySeq (fun n=>∑j:J,f j n):=by
  have ht:Tendsto (fun n=>∑j:J,f j n) atTop (𝓝 (∑j:J,limUnder atTop (f j))):=
    tendsto_finset_sum _ (fun j _=>(h j).tendsto_limUnder)
  exact ht.cauchySeq
theorem rawTopNativeFineFRowPhysicalCauchy432{k:ℕ}(a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      rawTopNativeFineFRowTensor432 k a c (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t))):=by
  obtain ⟨b,hb⟩:=rawTopNativeFineFRowPhysicalEventually432 a c x q
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨b,?_⟩
  intro u hu v hv
  rw [hb u hu,hb v hv,dist_self]
  exact hε

theorem rawTopNativeFineP3RootPhysicalCauchy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (x:LiftVector)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      rawTopNativeFineP3RootTensor432 steps row (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t))):=by
  unfold rawTopNativeFineP3RootTensor432 rawTopNativeTensorConcat432
  apply rawTopNativeRealCauchyFiniteSum432
  intro a
  apply rawTopNativeRealCauchyFiniteSum432
  intro c
  apply rawTopNativeRealCauchyAdd432
  · apply rawTopNativeRealCauchyMul432
    · apply rawTopNativeRealCauchyConst432
    · apply rawTopNativeRealCauchyMul432
      · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 1=>q (Fin.castAdd 2 t))
      · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 2=>q (Fin.natAdd 1 t))
  · apply rawTopNativeRealCauchyMul432
    · exact rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow a c x (fun t:Fin 1=>q (Fin.castAdd 2 t))
    · exact rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow a c x (fun t:Fin 2=>q (Fin.natAdd 1 t))

theorem rawTopNativeFineP4RootPhysicalCauchy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      rawTopNativeFineP4RootTensor432 steps row (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t))):=by
  unfold rawTopNativeFineP4RootTensor432 rawTopNativeFineP4WilsonQuarticTensor432 rawTopNativeTensorConcat432
  apply rawTopNativeRealCauchyAdd432
  · apply rawTopNativeRealCauchyFiniteSum432
    intro a
    apply rawTopNativeRealCauchyFiniteSum432
    intro c
    apply rawTopNativeRealCauchyAdd432
    · apply rawTopNativeRealCauchyAdd432
      · apply rawTopNativeRealCauchyMul432
        · apply rawTopNativeRealCauchyConst432
        · apply rawTopNativeRealCauchyAdd432
          · apply rawTopNativeRealCauchyMul432
            · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 1=>q (Fin.castAdd 3 t))
            · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 3=>q (Fin.natAdd 1 t))
          · apply rawTopNativeRealCauchyMul432
            · apply rawTopNativeRealCauchyConst432
            · apply rawTopNativeRealCauchyMul432
              · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 2=>q (Fin.castAdd 2 t))
              · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 2=>q (Fin.natAdd 2 t))
      · apply rawTopNativeRealCauchyMul432
        · exact rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow a c x (fun t:Fin 1=>q (Fin.castAdd 3 t))
        · exact rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow a c x (fun t:Fin 3=>q (Fin.natAdd 1 t))
    · apply rawTopNativeRealCauchyMul432
      · apply rawTopNativeRealCauchyConst432
      · apply rawTopNativeRealCauchyMul432
        · exact rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow a c x (fun t:Fin 2=>q (Fin.castAdd 2 t))
        · exact rawTopNativeFineERowPhysicalLimit432 J steps hA hJ κmin hmin hκ row hRow a c x (fun t:Fin 2=>q (Fin.natAdd 2 t))
  · apply rawTopNativeRealCauchyMul432
    · apply rawTopNativeRealCauchyConst432
    · apply rawTopNativeRealCauchyFiniteSum432
      intro a
      apply rawTopNativeRealCauchyFiniteSum432
      intro c
      apply rawTopNativeRealCauchyFiniteSum432
      intro d
      apply rawTopNativeRealCauchyMul432
      · apply rawTopNativeRealCauchyMul432
        · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 1=>q (Fin.castAdd 2 (Fin.castAdd 1 t)))
        · exact rawTopNativeFineFRowPhysicalCauchy432 a c x (fun t:Fin 1=>q (Fin.castAdd 2 (Fin.natAdd 1 t)))
      · apply rawTopNativeRealCauchyMul432
        · exact rawTopNativeFineFRowPhysicalCauchy432 a d x (fun t:Fin 1=>q (Fin.natAdd 2 (Fin.castAdd 1 t)))
        · exact rawTopNativeFineFRowPhysicalCauchy432 a d x (fun t:Fin 1=>q (Fin.natAdd 2 (Fin.natAdd 1 t)))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineP3RootPhysicalCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineP4RootPhysicalCauchy432
