import XuGap.OriginalMixedPackingComponents944
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
namespace XuGap.NativeSchwartz
noncomputable section
open XuGap
variable {X Seed Label:Type}[PseudoMetricSpace X][Fintype X]
/-- Original November §11.1 compulsory factor kinds, with literal
anchor halo thresholds. Frozen normalization has its own assigned
seed component and is not represented by this distance rule. -/
inductive OriginalShortMandatoryKind851
  | residualAction
  | affineRow
  | pairedWindowLog
  | likelihood
  | finePlaquettePartition
  | coarseNoisePartition
  | coverageTest
  | broadChart
  | regularHaarRatio
  deriving DecidableEq
def OriginalShortMandatoryKind851.radius:OriginalShortMandatoryKind851→ℝ
  | .residualAction | .affineRow | .pairedWindowLog=>200
  | .likelihood=>1
  | .finePlaquettePartition | .coarseNoisePartition | .coverageTest=>300
  | .broadChart | .regularHaarRatio=>304
theorem originalShortMandatoryRadius851 (k:OriginalShortMandatoryKind851):
    0≤k.radius ∧ k.radius≤304:=by cases k <;> norm_num [OriginalShortMandatoryKind851.radius]
def originalShortSeedHalo851 (loc:Seed→X)(r:ℝ)(s:Seed):Finset X:=by
  classical
  exact Finset.univ.filter (fun x=>dist x (loc s)≤500*r)
def originalShortMandatoryNear851
    (loc:Seed→X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)(l:Label)(s:Seed):Prop:=
  ∃ x∈anchors l,dist x (loc s)≤(kind l).radius*r
/-- Whole physical label, including both endpoints and its full
query support, belongs to the same seed halo by the original
304+8+30<500 calculation. -/
theorem originalShortMandatoryReadInside851
    (loc:Seed→X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors read:Label→Finset X)
    (hRead:∀ l x,x∈anchors l→∀ y,y∈read l→dist y x≤38*r)
    (l:Label)(s:Seed)(h:originalShortMandatoryNear851 loc r kind anchors l s):
    read l⊆originalShortSeedHalo851 loc r s:=by
  classical
  obtain ⟨x,hx,hs⟩:=h
  intro y hy
  change y∈Finset.univ.filter (fun z=>dist z (loc s)≤500*r)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  have hd:=dist_triangle y x (loc s)
  linarith [hRead l x hx y hy,hs]
/-- Two possible owners of the same physical factor, including a
factor with different incident anchor endpoints, are already joined
by the original 500r seed-halo intersection. No duplicate ownership. -/
theorem originalShortMandatoryOwnerJoin851
    (loc:Seed→X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (l:Label)(s t:Seed)
    (hs:originalShortMandatoryNear851 loc r kind anchors l s)
    (ht:originalShortMandatoryNear851 loc r kind anchors l t):
    (mixedPackingGraph944 (originalShortSeedHalo851 loc r)).Reachable s t:=by
  classical
  by_cases he:s=t
  · rw [he]
  obtain ⟨x,hx,hxs⟩:=hs
  obtain ⟨y,hy,hyt⟩:=ht
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  have h1:x∈originalShortSeedHalo851 loc r s:=by
    change x∈Finset.univ.filter (fun z=>dist z (loc s)≤500*r)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
  have h2:x∈originalShortSeedHalo851 loc r t:=by
    change x∈Finset.univ.filter (fun z=>dist z (loc t)≤500*r)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith [dist_triangle x y (loc t), hDiam l x hx y hy]⟩
  have ha:(mixedPackingGraph944 (originalShortSeedHalo851 loc r)).Adj s t:=
    ⟨he,fun hd=>(Finset.disjoint_left.mp hd) h1 h2⟩
  exact ha.reachable
#print axioms originalShortMandatoryRadius851
#print axioms originalShortMandatoryReadInside851
#print axioms originalShortMandatoryOwnerJoin851
end
end XuGap.NativeSchwartz
