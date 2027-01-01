import ActualHistoryCumulativeCovarianceAppend432
import ActualDiagonalHistoryRealSeam432

/-! Literal cumulative ordinary noise endpoints after actual
hard2 (no hard noise). Each suffix pulls the one original
κ^-1 term, with all ordinary alias factors kept. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistEmptyPull432 (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):
    actualHistCumulativePull432 actualHistEmptyCumulative432 G p i=G p i:=by
  have he:∀l:HistAlias 1,histAliasMomentum 1 p l=p:=by
    intro l
    funext j
    have hl:(l j).val=0:=by omega
    simp [histAliasMomentum,hl]
  simp [actualHistCumulativePull432,actualHistEmptyCumulative432,
    actualHistCumulativeFilter432,histLine,he]

theorem actualHistOrdinaryPullAdd432 (s:ActualOrdinaryHistoryStep)
    (G H:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):
    actualHistOrdinaryPull432 s (fun q j=>G q j+H q j) p i=
      actualHistOrdinaryPull432 s G p i+actualHistOrdinaryPull432 s H p i:=by
  simp [actualHistOrdinaryPull432,mul_add,Finset.sum_add_distrib,add_div]

theorem actualHistOrdinaryPullZero432 (s:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4):
    actualHistOrdinaryPull432 s (fun _ _=>0) p i=0:=by
  simp [actualHistOrdinaryPull432]

abbrev ActualHistNoiseEndpoint432:=ActualHistCumulative432×ℝ

def actualHistNoiseValue432 (ns:List ActualHistNoiseEndpoint432)(p:HistMomentum)(i:Fin 4):ℂ:=
  (ns.map (fun n=>actualHistCumulativePull432 n.1 (fun _ _=>(n.2:ℂ)⁻¹) p i)).sum

def actualHistNoisePropagate432 (s:ActualOrdinaryHistoryStep)
    (ns:List ActualHistNoiseEndpoint432):List ActualHistNoiseEndpoint432:=
  ns.map (fun n=>(actualHistAppendCumulative432 n.1 s,n.2))

theorem actualHistNoisePropagateValue432 (s:ActualOrdinaryHistoryStep)(hs:s.L%2=1)
    (ns:List ActualHistNoiseEndpoint432)(hOdd:∀n∈ns,n.1.width%2=1)
    (p:HistMomentum)(i:Fin 4):
    actualHistNoiseValue432 (actualHistNoisePropagate432 s ns) p i=
      actualHistOrdinaryPull432 s (actualHistNoiseValue432 ns) p i:=by
  induction ns with
  | nil=>
    change 0 = actualHistOrdinaryPull432 s (fun _ _=>0) p i
    rw [actualHistOrdinaryPullZero432]
  | cons n ns ih=>
    have hn:=hOdd n (by simp)
    have ht:∀m∈ns,m.1.width%2=1:=fun m hm=>hOdd m (by simp [hm])
    simp only [actualHistNoisePropagate432,List.map_cons,actualHistNoiseValue432,List.sum_cons]
    rw [actualHistCumulativePullAppend432 n.1 s hn hs]
    have htail:=ih ht
    change actualHistOrdinaryPull432 s _ p i+
      actualHistNoiseValue432 (actualHistNoisePropagate432 s ns) p i=_
    rw [htail]
    exact (actualHistOrdinaryPullAdd432 s _ _ p i).symm

structure ActualHistCumulativeCovState432 where
  base:ActualHistCumulative432
  noise:List ActualHistNoiseEndpoint432

def actualHistCovStateEmpty432:ActualHistCumulativeCovState432:=⟨actualHistEmptyCumulative432,[]⟩

def actualHistCovStateAppend432 (C:ActualHistCumulativeCovState432)(s:ActualOrdinaryHistoryStep):
    ActualHistCumulativeCovState432:=
  ⟨actualHistAppendCumulative432 C.base s,
    actualHistNoisePropagate432 s C.noise ++ [(actualHistEmptyCumulative432,s.κ)]⟩

def ActualHistCumulativeCovState432.value (C:ActualHistCumulativeCovState432)
    (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):ℂ:=
  actualHistCumulativePull432 C.base G p i+actualHistNoiseValue432 C.noise p i

def ActualHistCumulativeCovState432.Odd (C:ActualHistCumulativeCovState432):Prop:=
  C.base.width%2=1 ∧ ∀n∈C.noise,n.1.width%2=1

theorem actualHistAppendCumulativeOdd432 (C:ActualHistCumulative432)
    (s:ActualOrdinaryHistoryStep)(hC:C.width%2=1)(hs:s.L%2=1):
    (actualHistAppendCumulative432 C s).width%2=1:=by
  simp [actualHistAppendCumulative432,Nat.mul_mod,hC,hs]

theorem actualHistCovStateAppendOdd432 (C:ActualHistCumulativeCovState432)
    (s:ActualOrdinaryHistoryStep)(hC:C.Odd)(hs:s.L%2=1):
    (actualHistCovStateAppend432 C s).Odd:=by
  constructor
  · exact actualHistAppendCumulativeOdd432 C.base s hC.1 hs
  · intro n hn
    simp only [actualHistCovStateAppend432,List.mem_append,actualHistNoisePropagate432,
      List.mem_map,List.mem_singleton] at hn
    rcases hn with ⟨m,hm,rfl⟩|rfl
    · exact actualHistAppendCumulativeOdd432 m.1 s (hC.2 m hm) hs
    · change 1%2=1; decide

theorem actualHistCovStateAppendValue432 (C:ActualHistCumulativeCovState432)
    (s:ActualOrdinaryHistoryStep)(hC:C.Odd)(hs:s.L%2=1)
    (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):
    (actualHistCovStateAppend432 C s).value G p i=
      actualHistOrdinaryPull432 s (C.value G) p i+(s.κ:ℂ)⁻¹:=by
  unfold ActualHistCumulativeCovState432.value actualHistCovStateAppend432
  simp only [actualHistNoiseValue432,List.map_append,List.sum_append,List.map_singleton,
    List.sum_cons,List.sum_nil,add_zero,actualHistEmptyPull432]
  rw [actualHistCumulativePullAppend432 C.base s hC.1 hs]
  rw [show ((actualHistNoisePropagate432 s C.noise).map
      (fun n=>actualHistCumulativePull432 n.1 (fun _ _=>(n.2:ℂ)⁻¹) p i)).sum=
      actualHistOrdinaryPull432 s (actualHistNoiseValue432 C.noise) p i from
      actualHistNoisePropagateValue432 s hs C.noise hC.2 p i]
  rw [actualHistOrdinaryPullAdd432]
  change actualHistOrdinaryPull432 s (actualHistCumulativePull432 C.base G) p i +
    (actualHistOrdinaryPull432 s (actualHistNoiseValue432 C.noise) p i + (s.κ:ℂ)⁻¹) =
    actualHistOrdinaryPull432 s (actualHistCumulativePull432 C.base G) p i +
    actualHistOrdinaryPull432 s (actualHistNoiseValue432 C.noise) p i + (s.κ:ℂ)⁻¹
  ring

theorem actualHistCovFoldValue432
    (steps:List ActualOrdinaryHistoryStep)(base S:ActualDiagonalPoleSplit)
    (C:ActualHistCumulativeCovState432)(hOdd:C.Odd)(hS:ActualHistoryRealPoleSafe432 S)
    (hV:∀p,ActualHistoryRealPuncture432 p→∀i,S.Gmer p i=C.value base.Gmer p i)
    (hL:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ):
    ∀p,ActualHistoryRealPuncture432 p→∀i,
      (steps.foldl actualOrdinaryPoleStep S).Gmer p i=
      (steps.foldl actualHistCovStateAppend432 C).value base.Gmer p i:=by
  induction steps generalizing S C with
  | nil=>exact hV
  | cons s steps ih=>
    apply ih (actualOrdinaryPoleStep S s) (actualHistCovStateAppend432 C s)
    · exact actualHistCovStateAppendOdd432 C s hOdd (hL s (by simp))
    · exact actualOrdinaryHistoryRealPoleSafe432 S s hS
    · intro p hp i
      rw [actualOrdinaryGmerRecursion S s p i
        (hS _ (actualHistoryScalePuncture432 s.L s.hL p hp)) (hκ s (by simp)).ne',
        actualHistCovStateAppendValue432 C s hOdd (hL s (by simp))]
      unfold actualHistOrdinaryPull432
      congr 2
      apply Finset.sum_congr rfl
      intro l _
      dsimp only
      rw [hV _ (actualHistoryAliasPhysicalPuncture432 s.L s.hL p hp l) i]
    · intro t ht; exact hL t (by simp [ht])
    · intro t ht; exact hκ t (by simp [ht])

/-- Exact cumulative hard2 base and one real noise endpoint per
ordinary stage, on the actual real meromorphic domain only. -/
theorem actualDiagonalHistoryCumulativeCovariance432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)(i:Fin 4):
    (actualDiagonalHistory steps).Gmer p i=
      (steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).value
        actualHardTwoPoleSplit.Gmer p i:=by
  apply actualHistCovFoldValue432 steps actualHardTwoPoleSplit actualHardTwoPoleSplit
    actualHistCovStateEmpty432
  · constructor
    · decide
    · simp [actualHistCovStateEmpty432]
  · exact actualHardHistoryRealPoleSafe432
  · intro q hq j
    simp [ActualHistCumulativeCovState432.value,actualHistCovStateEmpty432,
      actualHistEmptyPull432,actualHistNoiseValue432]
  · exact hL
  · exact hκ
  · exact hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryCumulativeCovariance432
