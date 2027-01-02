import ActualOldNativeRawSineNoiseLocal432
import ActualOldNativeAnnularSameBorelRootedRecord432
/-! Original raw tagged moving Q, same actual shared lifted geometry
and actual ordered sample decoder. Direct native physical sine noise
Taylor around actual original rooted record on zero-extended cochain.
No Paper-coordinate or independent Q replacement. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (P:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
variable (U:Config N.val) (W:Config M.val) (Fweak:Finset (Link N.val)) (Cweak:Finset (Link M.val))
theorem actualOldNativeAnnularRawSineEndpoint432
    (Ubase:Config N.val)
    (a:Site M.val→TagA) (b:Link M.val→TagB) (hδQ:δQ≤1) (e:Link M.val) (c:Fin 3)
    (K:ℕ) (δ:ℝ) (hδ:0≤δ) (hsmall:25*(K:ℝ)*δ<1)
    (hpassF:3*(K:ℝ)*δ<δF) (hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hL:step.L≤K) (rev:FrameOrder≃FrameOrder)
    (hrev:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
      rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,rawPair432 G U y i i o=1)
    (hPLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,((G).pairPath y i j o).length≤K)
    (hRLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,((G).rootPath y i o).length≤K)
    (hFweak:∀f∈Fweak,chord (U f)≤δ) (hCweak:∀f∈Cweak,chord (W f)≤δ)
    (hPair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),f∈Fweak)
    (hRoot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),f∈Fweak)
    (hLine:∀j:TagB,∀f∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)),f∈Fweak)
    (he:e∈Cweak)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d):
    |curvature (W e*(rawPredictor432 G U a b hδQ e)⁻¹) c-
      (actualOldSineZeroNative432 W Cweak e c-
        actualFirstRecordRootedBondLinear432
          (actualFirstSharedSiteBondRecord432 N M step.L step.J
            (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) P Ubase) step.hL hNM e)
          (fun f=>actualOldSineZeroNative432 U Fweak f c))|≤
      (875*(K:ℝ)^2+38*K)*δ^2 :=by
  rw [actualOldNativeAnnularSameBorelRootedRecord432 (hNM:=hNM) P Ubase e]
  exact actualOldNativeRawSineNoiseLocal432 (hNM:=hNM) P axialDecode member decode δF δQ Cn U W Fweak Cweak
    a b hδQ e c K δ hδ hsmall hpassF hpassQ hL rev hrev hself hPLen hRLen
    hFweak hCweak hPair hRoot hLine he hMember
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawSineEndpoint432
