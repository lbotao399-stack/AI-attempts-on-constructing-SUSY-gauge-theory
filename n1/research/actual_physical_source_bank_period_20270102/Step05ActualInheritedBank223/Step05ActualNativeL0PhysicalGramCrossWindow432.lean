import Step05ActualNativeGaugePhysicalWindow432
import Step05ActualNativeP2PhysicalGramCrossWindow432

/-! Original gauge-row L0ᵀL0 common-window product comparison. Every
original gauge residue/color row is retained; true weighted L0 caps
and exact actual anchor tails pay exterior. Only actual registered
local L0 entries are compared, no independent Gram equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
variable {N M N' M':ℕ+}
local instance l0CrossN:NeZero N.val:=⟨N.ne_zero⟩
local instance l0CrossM:NeZero M.val:=⟨M.ne_zero⟩
local instance l0CrossN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance l0CrossM':NeZero M'.val:=⟨M'.ne_zero⟩
local instance l0CrossMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance l0CrossMetric':PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "Y"=>RawTopOriginalJointTangent432 N M
local notation "Y'"=>RawTopOriginalJointTangent432 N' M'
local notation "a"=>rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
local notation "a'"=>rawTopNativeJointAnchor432 (N:=N') (M:=M') step.L

theorem rawTopNativeL0PhysicalGramCrossWindow432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (C:Matrix (RawTopOriginalGaugeSite432 N) Y ℝ)(D:Matrix (RawTopOriginalGaugeSite432 N') Y' ℝ)
    (ρ K R E:ℝ)(hρ:0≤ρ)(hE:0≤E)
    (hC:rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N M step.L) a ρ C K)
    (hD:rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N' M' step.L) a' ρ D K)
    (x y:Y)(x' y':Y')
    (hx:dist (0:NativeSite M.val) (a x)≤R)(hy:dist (0:NativeSite M'.val) (a' y')≤R)
    (hLocalX:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |C (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w) x-
        D (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w) x'|≤E)
    (hLocalY:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |C (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w) y-
        D (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w) y'|≤E):
    |(Cᵀ*C) x y-(Dᵀ*D) x' y'|≤2*K*(E+K*Real.exp (-ρ*((P:ℝ)-R))):=by
  classical
  let e:=rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn
  let f:=rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm
  let c:=rawTopNativeFineGaugeAnchor432 N M step.L
  let d:=rawTopNativeFineGaugeAnchor432 N' M' step.L
  let t:=K*Real.exp (-ρ*((P:ℝ)-R))
  have ht:0≤t:=mul_nonneg hC.1 (Real.exp_nonneg _)
  have hC0:=rawTopNativeRectCapDowngrade432 c a ρ 0 hρ C K hC
  have hD0:=rawTopNativeRectCapDowngrade432 d a' ρ 0 hρ D K hD
  have hTL:∀i∈(Finset.univ:Finset (RawTopOriginalGaugeSite432 N))\(Finset.univ.image e),|Cᵀ x i|≤t:=by
    intro i hi
    have hne:∀q:RawTopNativeGaugePhysicalWindow432 step.L P,e q≠i:=by
      intro q hq;exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    have hh:=rawTopNativeGaugePhysicalWindowOutsideFar432 (hNM:=hNM) P hn i hne
    have hDist:(P:ℝ)-R≤dist (c i) (a x):=by linarith [dist_triangle (0:NativeSite M.val) (a x) (c i),dist_comm (a x) (c i)]
    change |C i x|≤t
    exact (rawTopNativeRectWeightedEntry432 c a C ρ K hC i x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hDist hρ])) hC.1)
  have hTR:∀j∈(Finset.univ:Finset (RawTopOriginalGaugeSite432 N'))\(Finset.univ.image f),|D j y'|≤t:=by
    intro j hj
    have hne:∀q:RawTopNativeGaugePhysicalWindow432 step.L P,f q≠j:=by
      intro q hq;exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    have hh:=rawTopNativeGaugePhysicalWindowOutsideFar432 (hNM:=hNM') P hm j hne
    have hDist:(P:ℝ)-R≤dist (d j) (a' y'):=by linarith [dist_triangle (0:NativeSite M'.val) (a' y') (d j),dist_comm (a' y') (d j)]
    exact (rawTopNativeRectWeightedEntry432 d a' D ρ K hD j y').trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hDist hρ])) hD.1)
  have h:=rawTopNativeCrossWindowProductEntryPrice432 Cᵀ C Dᵀ D e f x y x' y' K K E E t t
    (by simpa [rawTopNativeRectWeight432] using hC0.2.2 y)
    (by simpa [rawTopNativeRectWeight432] using hD0.2.2 x')
    (by simpa [rawTopNativeRectWeight432] using hC0.2.2 x)
    (by simpa [rawTopNativeRectWeight432] using hD0.2.2 y')
    hLocalX hLocalY hTL hTR hE hE ht ht
  exact h.trans_eq (by unfold t;ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeL0PhysicalGramCrossWindow432
