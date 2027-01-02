import ActualOldNativeAnnularRawSineEndpoint432
import ActualOldNativeRawQLocalUniformThreshold432
import ActualOldNativeRawWeakGaugeSelectedMask432
import ActualOldNativeRawGoodBondReadRoster432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open scoped BigOperators
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
-- Every actual successful pair/root/line read lies in the same literal
-- complete roster; weak values on it pay both the original masks and the
-- original raw sine residual in one fixed real parent gauge.
theorem actualOldNativeAnnularRawSineGaugeRead432
    (Ubase U:Config N.val)(V:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)(g:Site M.val→SU2)
    (K:ℕ)(α:ℝ)(hα:0≤α)(hsmall:25*(K:ℝ)*α<1)
    (hpassF:3*(K:ℝ)*α<δF)(hpassQ:(25*(K:ℝ)*α)^2/2<δQ)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hL:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hRead:∀f∈actualOldNativeRawGoodBondReads432 G e,
      chord (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) U f)≤α)
    (hV:chord (actualOldLocalGaugeField432 g V e)≤α)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    let gF:=fun x:Site N.val=>g (physicalParent step.L x)
    let U' :=actualOldLocalGaugeField432 gF U
    let V' :=actualOldLocalGaugeField432 g V
    let Q:=rawPredictor432 G U a b hδQ
    let E:=actualOldNativeRawGoodBondReads432 G e
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
      (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T Ubase) step.hL hNM e
    (rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e)∧
    |curvature (V' e*(actualOldLocalGaugeField432 g Q e)⁻¹) c-
      (curvature (V' e) c-actualFirstRecordRootedBondLinear432 D
        (fun f=>actualOldSineZeroNative432 U' E f c))|≤
      (875*(K:ℝ)^2+38*K)*α^2:=by
  intro gF U' V' Q E D
  have hP:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),f∈E:=by
    intro y hy i j o f hf
    exact actualOldNativeRawGoodBondPairReads432 G e y (by simpa using hy) i j o f hf
  have hR:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),f∈E:=by
    intro y hy i o f hf
    unfold E actualOldNativeRawGoodBondReads432
    apply Finset.mem_union_left
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact Finset.mem_union_left _ (actualOldNativeRawRootReadMem432 G _ i o f hf)
    · exact Finset.mem_union_right _ (actualOldNativeRawRootReadMem432 G _ i o f hf)
  have hS:∀j:TagB,∀f∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)),f∈E:=
    fun j f hf=>actualOldNativeRawGoodBondLineReads432 G e j f hf
  have hmask:=actualOldNativeRawWeakGaugeSelectedMask432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn gF U a hδQ e K α hα hsmall hpassF hpassQ hδF hF hL
    (fun _ _ i j o=>hPLen i j o) (fun _ _ i o=>hRLen i o)
    (fun y hy i j o f hf=>hRead f (hP y hy i j o f hf))
    (fun y hy i o f hf=>hRead f (hR y hy i o f hf))
    (fun j f hf=>hRead f (hS j f hf))
  refine ⟨hmask,?_⟩
  have hQ:=actualOldNativeRawUniformParentGaugeAtThreshold432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn hδF hF g U a b hδQ e
  let rev:=actualOldNativeRawReverseOrderEquiv432
  have hrev:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
      rawPair432 G U' y j i (rev o)=(rawPair432 G U' y i j o)⁻¹:=
    fun y _ i j o=>actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U' y i j o
  have hself:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,
      rawPair432 G U' y i i o=1:=
    fun y _ i o=>actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U' y i o
  have h:=actualOldNativeAnnularRawSineEndpoint432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn U' V' E ({e}:Finset (Link M.val)) Ubase a b hδQ e c K α hα hsmall hpassF hpassQ
    hL rev hrev hself (fun _ _ i j o=>hPLen i j o) (fun _ _ i o=>hRLen i o)
    hRead (fun f hf=>by have he:f=e:=Finset.mem_singleton.mp hf; subst f; exact hV)
    hP hR hS (by simp) hMember
  rw [actualOldSineZeroNative432,if_pos (Finset.mem_singleton_self e)] at h
  rw [hQ]
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawSineGaugeRead432
