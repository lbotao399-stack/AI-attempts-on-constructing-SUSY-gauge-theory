import Step05ActualNativeJointWindowTailPrice432
import Step05ActualNativeCrossPeriodInversePrice432

/-! Two true actual original joint tangent periods and their common
literal lifted cell roster. Given the actual weighted matrix/inverse
caps (as already proved for physical Q0) and actual local entry
comparison, exact inverse-window identity bounds the same two inverse
entries. Exterior assumptions are discharged using real native anchors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M N' M':ℕ+}
local instance jCrossN:NeZero N.val:=⟨N.ne_zero⟩
local instance jCrossM:NeZero M.val:=⟨M.ne_zero⟩
local instance jCrossN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance jCrossM':NeZero M'.val:=⟨M'.ne_zero⟩
local instance jCrossMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance jCrossMetric':PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "Y"=>RawTopOriginalJointTangent432 N M
local notation "Y'"=>RawTopOriginalJointTangent432 N' M'
local instance jCrossDecidable:DecidableEq Y:=Classical.decEq _
local instance jCrossDecidable':DecidableEq Y':=Classical.decEq _
local notation "a"=>rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
local notation "a'"=>rawTopNativeJointAnchor432 (N:=N') (M:=M') step.L

theorem rawTopNativeActualJointCrossWindowInversePrice432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (A U:Matrix Y Y ℝ)(B V:Matrix Y' Y' ℝ)(hUA:U*A=1)(hBV:B*V=1)
    (ρ σ K KQ R E:ℝ)(hρ:0≤ρ)(hσ:0≤σ)(hE:0≤E)
    (hU:rawTopNativeRectCap432 a a ρ U K)(hV:rawTopNativeRectCap432 a' a' ρ V K)
    (hA:rawTopNativeRectCap432 a a σ A KQ)(hB:rawTopNativeRectCap432 a' a' σ B KQ)
    (x y:RawTopNativeJointPhysicalWindow432 step.L P)
    (hx:dist (0:NativeSite M.val) (a (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hn x))≤R)
    (hy:dist (0:NativeSite M'.val) (a' (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM') P hm y))≤R)
    (hD:∀i j:RawTopNativeJointPhysicalWindow432 step.L P,
      |B (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM') P hm i) (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM') P hm j)-
       A (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hn i) (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hn j)|≤E):
    |U (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hn x) (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hn y)-
      V (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM') P hm x) (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM') P hm y)|≤
      K*K*E+K*KQ*(2*(K*Real.exp (-ρ*((P:ℝ)-R)))):=by
  classical
  let e:=rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hn
  let f:=rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM') P hm
  let t:=K*Real.exp (-ρ*((P:ℝ)-R))
  have ht:0≤t:=by unfold t;exact mul_nonneg hU.1 (Real.exp_pos _).le
  have hU0:=rawTopNativeRectCapDowngrade432 a a ρ 0 hρ U K hU
  have hV0:=rawTopNativeRectCapDowngrade432 a' a' ρ 0 hρ V K hV
  have hA0:=rawTopNativeRectCapDowngrade432 a a σ 0 hσ A KQ hA
  have hB0:=rawTopNativeRectCapDowngrade432 a' a' σ 0 hσ B KQ hB
  have hTL:∀i∈(Finset.univ:Finset Y)\(Finset.univ.image e),|U (e x) i|≤t:=by
    intro i hi
    have hi':∀q:RawTopNativeJointPhysicalWindow432 step.L P,e q≠i:=by
      intro q hq
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    exact (rawTopNativeActualJointWindowTailPrice432 (hNM:=hNM) P hn U ρ K R hρ hU (e x) i hx hi').1
  have hTR:∀j∈(Finset.univ:Finset Y')\(Finset.univ.image f),|V j (f y)|≤t:=by
    intro j hj
    have hj':∀q:RawTopNativeJointPhysicalWindow432 step.L P,f q≠j:=by
      intro q hq
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    exact (rawTopNativeActualJointWindowTailPrice432 (hNM:=hNM') P hm V ρ K R hρ hV (f y) j hy hj').2
  have hh:=rawTopNativeCrossWindowInversePrice432 A B U V e f x y hUA hBV K KQ E t t hU.1 hA.1 hE
    (by simpa [rawTopNativeRectWeight432] using hU0.2.1 (e x))
    (by simpa [rawTopNativeRectWeight432] using hV0.2.2 (f y))
    (fun j=>by simpa [rawTopNativeRectWeight432] using hA0.2.2 j)
    (fun i=>by simpa [rawTopNativeRectWeight432] using hB0.2.1 i)
    hD hTL hTR ht ht
  exact hh.trans_eq (by unfold t;ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualJointCrossWindowInversePrice432
