import ActualOldWilsonRawRange432
import ActualOldEquationRawPathTerms

/-! Actual old raw grouped overlap coefficient and physical
rotor derivative read equality. All true grouped H/T^k and
last T^r block reads precede absolute values. The exact
continuous raw rotor acts identically on equal stored reads;
derivative equality uses equality of whole curves, not a
differentiated Borel selector. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped Matrix BigOperators
noncomputable section
variable {n k:ℕ}[NeZero n]

theorem actualOldGroupedTBlockReads432(k:ℕ)(χ:ℝ→ℝ)
    (U V:Config n)(x y:Site n)
    (hr:∀e∈actualOldFullBlockReads x y (2*k+2),U e=V e):
    actualOldGroupedTBlock k χ U x y=actualOldGroupedTBlock k χ V x y:=by
  have h:actualOldSiteBlock ((slack (wilsonH U))^k) x y=
      actualOldSiteBlock ((slack (wilsonH V))^k) x y:=
    (actualOldSlackRange432.pow k).local U V x y (fun e he=>hr e
      (Finset.mem_union_left _ (actualOldAllRouteReadsMono432 x (by omega : k*2≤2*k+2) he)))
  unfold actualOldGroupedTBlock
  rw [h]

theorem actualOldGroupedSignPathCoeffReads432(χ:ℝ→ℝ)
    (U V:Config n)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (hr:∀e∈actualOldGroupedSignPathReads x y d,U e=V e):
    actualOldGroupedSignPathCoeff χ U x y d=actualOldGroupedSignPathCoeff χ V x y d:=by
  have hH:actualOldSiteBlock (wilsonH U) x (d.mid 0)=
      actualOldSiteBlock (wilsonH V) x (d.mid 0):=
    actualOldWilsonHRange432.local U V x (d.mid 0) (fun e he=>hr e
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (actualOldAllRouteReadsMono432 x (by omega : 1≤3) he)))))
  have hT:∀i:Fin d.j,actualOldGroupedTBlock k χ U
      (d.mid i.castSucc) (d.mid i.succ)=actualOldGroupedTBlock k χ V
      (d.mid i.castSucc) (d.mid i.succ):=by
    intro i
    exact actualOldGroupedTBlockReads432 k χ U V _ _ (fun e he=>hr e
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩))))
  have hR:actualOldSiteBlock ((slack (wilsonH U))^d.r.val) (d.mid (Fin.last d.j)) y=
      actualOldSiteBlock ((slack (wilsonH V))^d.r.val) (d.mid (Fin.last d.j)) y:=
    (actualOldSlackRange432.pow d.r.val).local U V _ _ (fun e he=>hr e
      (Finset.mem_union_right _ (Finset.mem_union_left _
        (actualOldAllRouteReadsMono432 _ (by omega : d.r.val*2≤2*d.r.val+2) he))))
  have hList:(List.ofFn (fun i:Fin d.j=>actualOldGroupedTBlock k χ U
      (d.mid i.castSucc) (d.mid i.succ)))=
      (List.ofFn (fun i:Fin d.j=>actualOldGroupedTBlock k χ V
      (d.mid i.castSucc) (d.mid i.succ))):=congrArg List.ofFn (funext hT)
  unfold actualOldGroupedSignPathCoeff
  rw [hH,hR,hList]

theorem actualOldTrueGroupedDPathCoeffReads432
    (U V:Config n)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (i j:OldFermionFiber)
    (hr:∀e∈actualOldGroupedSignPathReads x y d,U e=V e):
    actualOldTrueGroupedDPathCoeff U x y d i j=
      actualOldTrueGroupedDPathCoeff V x y d i j:=by
  unfold actualOldTrueGroupedDPathCoeff actualOldGroupedDPathCoeff
  rw [actualOldGroupedSignPathCoeffReads432 _ U V x y d hr]

theorem actualOldRotorSameHeldRead432
    (U V:Config n)(e f:Link n)(a:Fin 3)(t:ℝ)(h:U f=V f):
    (colorRotation e a).flow.move t U f=(colorRotation e a).flow.move t V f:=by
  simp [LinkRotation.flow,colorRotation,singleCurve,Pi.mul_apply,h]

theorem actualOldGroupedDPathStrikeReadsEq432
    (U V:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (i j:OldFermionFiber)
    (hr:∀f∈actualOldGroupedSignPathReads x y d,U f=V f):
    actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x y d i j=
      actualOldGroupedDPathStrike (actualOldGroupedCutoff k) V e a x y d i j:=by
  unfold actualOldGroupedDPathStrike
  have h: (fun t=>actualOldGroupedDPathCoeff (actualOldGroupedCutoff k)
      ((colorRotation e a).flow.move t U) x y d i j)=
      (fun t=>actualOldGroupedDPathCoeff (actualOldGroupedCutoff k)
      ((colorRotation e a).flow.move t V) x y d i j):=by
    funext t
    exact actualOldTrueGroupedDPathCoeffReads432 _ _ x y d i j
      (fun f hf=>actualOldRotorSameHeldRead432 U V e f a t (hr f hf))
  rw [h]

theorem actualOldTrueGroupedDPathSiteStrikeReads432
    (U V:Config n)(p:Site n)(ν:Fin 4)(a:Fin 3)
    (x y:Site n)(d:ActualOldGroupedSignPath n k)(i j:OldFermionFiber)
    (hr:∀e∈actualOldGroupedDPathStrikeReads p ν x y d,U e=V e):
    actualOldTrueGroupedDPathSiteStrike U p ν a x y d i j=
      actualOldTrueGroupedDPathSiteStrike V p ν a x y d i j:=by
  have hreads:∀e∈actualOldGroupedSignPathReads x y d,U e=V e:=
    fun e he=>hr e (by simp [actualOldGroupedDPathStrikeReads,he])
  have hback:U (retreat p ν,ν)=V (retreat p ν,ν):=
    hr _ (by simp [actualOldGroupedDPathStrikeReads])
  unfold actualOldTrueGroupedDPathSiteStrike actualOldGroupedDPathSiteStrike
  simp_rw [actualOldGroupedDPathStrikeReadsEq432 U V _ _ x y d i j hreads,hback]

theorem actualOldHolonomyReadEq432
    (U V:Config n)(x:Site n)(p:List Step)
    (hr:∀e∈actualOldRouteRead x p,U e=V e):
    holonomy U x p=holonomy V x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have he:=hr (actualOldStepRead x s) (by simp [actualOldRouteRead])
    have hh:=ih (move x s) (fun e he=>hr e (by simp [actualOldRouteRead,he]))
    rcases s with ⟨μ,b⟩
    cases b <;> simp [holonomy,edge,actualOldStepRead] at he ⊢ <;> rw [he,hh]

theorem actualOldCurvatureSpinReadEq432
    (U V:Config n)(x:Site n)(a:Fin 3)
    (hr:∀e∈actualOldFullCloverReads x,U e=V e):
    curvatureSpin U x a=curvatureSpin V x a:=by
  have hc:∀ρ σ l:Fin 4,
      holonomy U x (cloverLeaves ρ σ l)=holonomy V x (cloverLeaves ρ σ l):=
    fun ρ σ l=>actualOldHolonomyReadEq432 U V x _ (fun e he=>hr e
      (Finset.mem_biUnion.mpr ⟨(ρ,σ,l),Finset.mem_univ _,List.mem_toFinset.mpr he⟩))
  simp_rw [curvatureSpin,curvatureCoord,clover,hc]

theorem actualOldEquationPathCoeffReadEq432(β h t:ℝ)(U V:Config n)
    (x:Site n)(α:Fin 2)(q:ActualOldEquationRawPath n k)
    (hr:∀e∈actualOldEquationPathReads x q,U e=V e):
    actualOldEquationPathCoeff β h t U x α q=actualOldEquationPathCoeff β h t V x α q:=by
  cases q with
  | e1 a b i d=>
    have hc:=actualOldCurvatureSpinReadEq432 U V x a
      (fun e he=>hr e (Finset.mem_union_left _ he))
    have hd:=actualOldTrueGroupedDPathCoeffReads432 U V x i.1 d
      (originalPlusIndex b,a) i.2 (fun e he=>hr e (Finset.mem_union_right _ he))
    simp [actualOldEquationPathCoeff,hc,hd]
  | e2Trace ν a b q d=>
    simp only [actualOldEquationPathCoeff]
    rw [actualOldTrueGroupedDPathSiteStrikeReads432 U V x ν a q.1 q.1 d q.2 q.2 hr]
  | e2Row ν a b i d=>
    simp [actualOldEquationPathCoeff,actualOldTrueGroupedDPathSiteStrikeReads432 U V
      x ν a x i.1 d (originalMinusIndex b,a) i.2 hr]
  | e2Triple ν i j l q d=>
    simp [actualOldEquationPathCoeff,actualOldTrueGroupedDPathSiteStrikeReads432 U V
      x ν i.2.2 l.1 q.1 d l.2 q.2 hr]

end
end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldEquationPathCoeffReadEq432
