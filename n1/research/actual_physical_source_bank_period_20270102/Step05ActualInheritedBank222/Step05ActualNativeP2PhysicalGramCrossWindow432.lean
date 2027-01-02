import Step05ActualNativeP2RowPhysicalWindow432
import Step05ActualNativeJointPhysicalWindow432
import Step05ActualNativeRectangularWeightedAdd432
import Step05ActualNativeCrossPeriodProductCore432

/-! Original actual full P2 read Gram comparison on the genuine
complete signed row windows. The before-period weighted C caps feed
actual exterior prices; only the local common-window C entry source
comparison remains explicit, not an independent Gram equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators

theorem rawTopNativeRectWeightedEntry432{R S X:Type}[Fintype R][Fintype S][PseudoMetricSpace X]
    (a:R→X)(b:S→X)(C:Matrix R S ℝ)(ρ K:ℝ)(h:rawTopNativeRectCap432 a b ρ C K)(i:R)(j:S):
    |C i j|≤K*Real.exp (-ρ*dist (a i) (b j)):=by
  have hs:rawTopNativeRectWeight432 a b ρ C i j≤K:=
    (Finset.single_le_sum (f:=fun k:S=>rawTopNativeRectWeight432 a b ρ C i k)
      (fun _ _=>by unfold rawTopNativeRectWeight432;positivity) (Finset.mem_univ j)).trans (h.2.1 i)
  unfold rawTopNativeRectWeight432 at hs
  have hm:=mul_le_mul_of_nonneg_right hs (Real.exp_nonneg (-ρ*dist (a i) (b j)))
  have he:Real.exp (ρ*dist (a i) (b j))*|C i j| *Real.exp (-ρ*dist (a i) (b j))=|C i j|:=by
    rw [show Real.exp (ρ*dist (a i) (b j))*|C i j| *Real.exp (-ρ*dist (a i) (b j))=
      |C i j| *(Real.exp (ρ*dist (a i) (b j))*Real.exp (-ρ*dist (a i) (b j))) by ring,←Real.exp_add]
    rw [show ρ*dist (a i) (b j)+ -ρ*dist (a i) (b j)=0 by ring,Real.exp_zero,mul_one]
  rw [he] at hm
  exact hm

variable {N M N' M':ℕ+}
local instance p2CrossN:NeZero N.val:=⟨N.ne_zero⟩
local instance p2CrossM:NeZero M.val:=⟨M.ne_zero⟩
local instance p2CrossN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance p2CrossM':NeZero M'.val:=⟨M'.ne_zero⟩
local instance p2CrossMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance p2CrossMetric':PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "Y"=>RawTopOriginalJointTangent432 N M
local notation "Y'"=>RawTopOriginalJointTangent432 N' M'
local notation "a"=>rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
local notation "a'"=>rawTopNativeJointAnchor432 (N:=N') (M:=M') step.L

theorem rawTopNativeP2PhysicalGramCrossWindow432(cut center:RawTopOrdinaryCoordinate432 N)
    (cut' center':RawTopOrdinaryCoordinate432 N')(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (C:Matrix (RawTopNativeJointRow432 N M) Y ℝ)(D:Matrix (RawTopNativeJointRow432 N' M') Y' ℝ)
    (ρ K R E:ℝ)(hρ:0≤ρ)(hE:0≤E)
    (hC:rawTopNativeRectCap432 (rawTopNativeP2RowAnchor432 N M step.L cut center) a ρ C K)
    (hD:rawTopNativeRectCap432 (rawTopNativeP2RowAnchor432 N' M' step.L cut' center') a' ρ D K)
    (x y:Y)(x' y':Y')
    (hx:dist (0:NativeSite M.val) (a x)≤R)(hy:dist (0:NativeSite M'.val) (a' y')≤R)
    (hLocalX:∀w:RawTopNativeP2RowPhysicalWindow432 step.L P,
      |C (rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM) cut center P hn w) x-
        D (rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM') cut' center' P hm w) x'|≤E)
    (hLocalY:∀w:RawTopNativeP2RowPhysicalWindow432 step.L P,
      |C (rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM) cut center P hn w) y-
        D (rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM') cut' center' P hm w) y'|≤E):
    |(Cᵀ*C) x y-(Dᵀ*D) x' y'|≤2*K*(E+K*Real.exp (-ρ*((P:ℝ)-R))):=by
  classical
  let e:=rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM) cut center P hn
  let f:=rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM') cut' center' P hm
  let c:=rawTopNativeP2RowAnchor432 N M step.L cut center
  let d:=rawTopNativeP2RowAnchor432 N' M' step.L cut' center'
  let t:=K*Real.exp (-ρ*((P:ℝ)-R))
  have ht:0≤t:=mul_nonneg hC.1 (Real.exp_nonneg _)
  have hC0:=rawTopNativeRectCapDowngrade432 c a ρ 0 hρ C K hC
  have hD0:=rawTopNativeRectCapDowngrade432 d a' ρ 0 hρ D K hD
  have hTL:∀i∈(Finset.univ:Finset (RawTopNativeJointRow432 N M))\(Finset.univ.image e),|Cᵀ x i|≤t:=by
    intro i hi
    have hne:∀q:RawTopNativeP2RowPhysicalWindow432 step.L P,e q≠i:=by
      intro q hq;exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    have hh:=rawTopNativeP2RowPhysicalWindowOutsideFar432 (hNM:=hNM) cut center P hn i hne
    have hDist:(P:ℝ)-R≤dist (c i) (a x):=by linarith [dist_triangle (0:NativeSite M.val) (a x) (c i),dist_comm (a x) (c i)]
    change |C i x|≤t
    exact (rawTopNativeRectWeightedEntry432 c a C ρ K hC i x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hDist hρ])) hC.1)
  have hTR:∀j∈(Finset.univ:Finset (RawTopNativeJointRow432 N' M'))\(Finset.univ.image f),|D j y'|≤t:=by
    intro j hj
    have hne:∀q:RawTopNativeP2RowPhysicalWindow432 step.L P,f q≠j:=by
      intro q hq;exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    have hh:=rawTopNativeP2RowPhysicalWindowOutsideFar432 (hNM:=hNM') cut' center' P hm j hne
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
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2PhysicalGramCrossWindow432
