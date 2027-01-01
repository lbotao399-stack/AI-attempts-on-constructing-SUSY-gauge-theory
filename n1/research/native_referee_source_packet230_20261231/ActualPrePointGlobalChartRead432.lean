import ActualPrePointCompactIntegrand432
import ActualPrePointKernelPatch432
import ActualHalfDisjoinedArbitraryWordContinuity432
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Actual full disjoined word read from local strict-time
physical reads. The finite compact cover is split independently
in each original slot (no arbitrary joint-test W). Each resulting
product has ONE actual rotation chart; exact W multilinearity
and the finite tensor integral expansion combine their reads.
-/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Matrix Complex MeasureTheory Filter Metric TargetReconstruction.Periodic
open TargetReconstruction.Periodic.Chain TargetReconstruction.Periodic.Chain.Broad
open TargetReconstruction.Words
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualCompactChartRadius {k : ℕ} (K : Fin k→Set Space)
    (hc : ∀ i,IsCompact (K i))
    (sep : ∀ i j,i≠j→Disjoint (K i) (K j)) :
    ∃ δ>0,∀ x : Fin k→Space,(∀ i,x i∈K i)→
      ∃ n : UnitDirection,∀ y∈Metric.ball x δ,strictTime (directionChart n y) := by
  let P : Set (Fin k→Space) := Set.pi Set.univ K
  let C (n : UnitDirection) : Set (Fin k→Space) :=
    {x | strictTime (directionChart n x)}
  have hP : IsCompact P := isCompact_pi_infinite hc
  have hC (n : UnitDirection) : IsOpen (C n) :=
    (strictTime_open k).preimage (directionChart_smooth n).continuous
  have hcover : P⊆⋃ n,C n := by
    intro x hx
    have hi : Function.Injective x := by
      intro i j he
      by_contra hne
      have hi := hx i (Set.mem_univ i)
      have hj := hx j (Set.mem_univ j)
      rw [←he] at hj
      exact Set.disjoint_left.mp (sep i j hne) hi hj
    obtain ⟨n,hn⟩ := actualChartExists x hi
    exact Set.mem_iUnion.2 ⟨n,hn⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric hP hC hcover
  exact ⟨δ,hδ,fun x hx=>hd x (fun i _=>hx i)⟩

/-- On the actual compactly supported product in one rotation
chart, patch overlap equality implies exact global-patched
integral; outside the support product the integrand is zero. -/
theorem actualLocalToPatchedIntegral (o : Ops V) (K : Points V)
    (overlap : ∀ k (x : Fin k→Space) (n m : UnitDirection),
      strictTime (directionChart n x)→strictTime (directionChart m x)→
      actualLocalKernel o K n x=actualLocalKernel o K m x)
    {k : ℕ} (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test)
    (hchart : ∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→
      strictTime (directionChart n x)) :
    (∫ x : Fin k→Space,(∏ i,g i (x i))*actualLocalKernel o K n x v)=
      ∫ x : Fin k→Space,(∏ i,g i (x i))*actualPatchedKernel o K k x v := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hs : ∀ i,x i∈tsupport (g i)
  · rw [actualPatchedChartEq o K overlap x n (hchart x hs)]
  · push_neg at hs
    obtain ⟨i,hi⟩ := hs
    have hz : g i (x i)=0 := image_eq_zero_of_notMem_tsupport hi
    have hp : (∏ j,g j (x j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [hp]

/-- Exact full native finite slot-cover assembly. Its local
physical integral read is on arbitrary compact profiles in one
chart, as proved by the same actual sharp-slab Fourier source;
no pointwise expectation product or arbitrary joint W input. -/
theorem actualGlobalIndexedChartRead (o : Ops V) (K : Points V)
    (W : Word V→ℂ) (law : SmearedLaws W)
    (overlap : ∀ k (x : Fin k→Space) (n m : UnitDirection),
      strictTime (directionChart n x)→strictTime (directionChart m x)→
      actualLocalKernel o K n x=actualLocalKernel o K m x)
    (smooth : ∀ k v,ContDiffOn ℝ ∞
      (fun x=>actualPatchedKernel o K k x v) {x | Function.Injective x})
    (localRead : ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test),
      Disjoined (word v g)→
      (∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→
        strictTime (directionChart n x))→
      W (word v g)=∫ x : Fin k→Space,(∏ i,g i (x i))*actualLocalKernel o K n x v)
    {k : ℕ} (v : Fin k→V) (f : Fin k→Test) (hw : Disjoined (word v f)) :
    W (word v f)=value (actualPatchedKernel o K) (word v f) := by
  classical
  let S (i : Fin k) := tsupport (f i)
  have hc (i : Fin k) : HasCompactSupport (f i) :=
    hw.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hs (i j : Fin k) (hij : i≠j) : Disjoint (S i) (S j) := by
    have hpair := List.pairwise_ofFn.mp hw.2
    rcases lt_or_gt_of_ne hij with h|h
    · exact hpair h
    · exact (hpair h).symm
  obtain ⟨δc,hδc,hchart⟩ := actualCompactChartRadius S hc hs
  obtain ⟨δ,hδ,hmargin⟩ := actualHalfCommonMargin hw
  have sep (i j : Fin k) (hij : i≠j) (x : Space) (hx : x∈S i)
      (y : Space) (hy : y∈S j) : δ≤dist x y := by
    have hpair := List.pairwise_ofFn.mp hmargin
    rcases lt_or_gt_of_ne hij with h|h
    · rw [dist_eq_norm]
      exact hpair h x hx y hy
    · rw [dist_comm,dist_eq_norm]
      exact hpair h y hy x hx
  let ρ := min (δ/8) (δc/2)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρδ : ρ≤δ/8 := min_le_left _ _
  have hρc : ρ≤δc/2 := min_le_right _ _
  let r := min (ρ/16) 1
  have hr : 0<r := lt_min (by positivity) one_pos
  have hrρ : r≤ρ/16 := min_le_left _ _
  obtain ⟨_,_,_,_,sp⟩ := Periodic.splitNode 0
  choose n c g sumg hg hnorm using fun i=>sp (f i) (hc i) r hr (min_le_right _ _)
  let A (i : Fin k) : Finset (Fin (n i)) := Finset.univ.filter fun j=>g i j≠0
  have hA (i : Fin k) (j : Fin (n i)) (hj : j∈A i) : g i j≠0 :=
    (Finset.mem_filter.mp hj).2
  let y (i : Fin k) (j : Fin (n i)) : Space :=
    if h : g i j≠0 then (Chain.supp_nonempty h).some else 0
  have hy (i : Fin k) (j : Fin (n i)) (hj : j∈A i) :
      y i j∈tsupport (g i j) := by
    simp only [y,dif_pos (hA i j hj)]
    exact (Chain.supp_nonempty (hA i j hj)).some_mem
  have hpiece (i : Fin k) (j : Fin (n i)) (hj : j∈A i) :
      tsupport (g i j)⊆closedBall (y i j) (ρ/4) :=
    witnessBall hr hrρ (hg i j).2 (hy i j hj)
  have hfSum (i : Fin k) : f i=∑ j∈A i,g i j := by
    rw [sumg i,A,Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _=>?_
    by_cases h : g i j=0 <;> simp [h]
  let B (i : Fin k) : Set Space := ⋃ j∈A i,closedBall (y i j) ρ
  let B' (i : Fin k) : Set Space := ⋃ j∈A i,closedBall (y i j) (ρ/2)
  have hB (i : Fin k) : IsCompact (B i) :=
    (A i).isCompact_biUnion fun _ _=>isCompact_closedBall _ _
  have hB' (i : Fin k) : IsClosed (B' i) := isClosed_biUnion_finset fun _ _=>isClosed_closedBall
  have hBsep (i j : Fin k) (hij : i≠j) : Disjoint (B i) (B j) := by
    refine Set.disjoint_left.2 fun x hx hx'=>?_
    have hx1 : ∃ p∈A i,x∈closedBall (y i p) ρ := by
      simpa only [B,Set.mem_iUnion,exists_prop] using hx
    have hx2 : ∃ q∈A j,x∈closedBall (y j q) ρ := by
      simpa only [B,Set.mem_iUnion,exists_prop] using hx'
    obtain ⟨p,hp,hxp⟩ := hx1
    obtain ⟨q,hq,hxq⟩ := hx2
    have hd := sep i j hij _ ((hg i p).1 (hy i p hp)) _ ((hg j q).1 (hy j q hq))
    have h1 := mem_closedBall.mp hxp
    have h2 := mem_closedBall.mp hxq
    rw [dist_comm] at h1
    linarith [dist_triangle (y i p) x (y j q)]
  choose T hT hOne using fun i=>finiteBallCutoff (A i) (y i) hρ
  obtain ⟨L,hL⟩ := multilinear_sets law v B hB hBsep T hT
  have hread (z : Fin k→Test) (hz : ∀ i,tsupport (z i)⊆B' i) :
      L z=W (word v z) := by
    rw [hL,show (fun j=>T j (z j))=z from funext fun j=>hOne j _ (hz j)]
  have hpieceBase (i : Fin k) (j : Fin (n i)) (hj : j∈A i) :
      tsupport (g i j)⊆B' i := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨j,Set.mem_iUnion.2 ⟨hj,
      closedBall_subset_closedBall (by linarith) (hpiece i j hj hx)⟩⟩
  have hbase (i : Fin k) : tsupport (f i)⊆B' i := by
    rw [hfSum i]
    exact sumSupportSubset _ _ (hB' i) (hpieceBase i)
  have hlBase : L f=∑ b∈Fintype.piFinset A,L (fun i=>g i (b i)) := by
    rw [show f=(fun i=>∑ j∈A i,g i j) from funext hfSum]
    exact L.map_sum_finset g A
  have hW : W (word v f)=∑ b∈Fintype.piFinset A,W (word v fun i=>g i (b i)) := by
    rw [←hread f hbase,hlBase]
    apply Finset.sum_congr rfl
    intro b hb
    exact hread _ (fun i=>hpieceBase i (b i) (Fintype.mem_piFinset.mp hb i))
  let G := actualPatchedKernel o K
  let F (b : ∀ i,Fin (n i)) (x : Fin k→Space) := (∏ i,g i (b i) (x i))*G k x v
  have hDisj (b : ∀ i,Fin (n i)) (hb : b∈Fintype.piFinset A) :
      Disjoined (word v fun i=>g i (b i)) := by
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact (hc i).of_isClosed_subset (isClosed_tsupport _) (hg i (b i)).1
    · exact List.pairwise_ofFn.mpr fun i j hij=>
        (hs i j hij.ne).mono (hg i (b i)).1 (hg j (b j)).1
  have hterm (b : ∀ i,Fin (n i)) (hb : b∈Fintype.piFinset A) :
      W (word v fun i=>g i (b i))=∫ x,F b x := by
    have hm (i : Fin k) : b i∈A i := Fintype.mem_piFinset.mp hb i
    let z (i : Fin k) := y i (b i)
    have hz (i : Fin k) : z i∈S i := (hg i (b i)).1 (hy i (b i) (hm i))
    obtain ⟨d,hd⟩ := hchart z hz
    have hd' (x : Fin k→Space) (hx : ∀ i,x i∈tsupport (g i (b i))) :
        strictTime (directionChart d x) := by
      apply hd x
      apply (dist_pi_lt_iff hδc).2
      intro i
      have hb := mem_closedBall.mp (hpiece i (b i) (hm i) (hx i))
      linarith
    exact (localRead k d v _ (hDisj b hb) hd').trans
      (actualLocalToPatchedIntegral o K overlap d v _ hd')
  have hi (b : ∀ i,Fin (n i)) (hb : b∈Fintype.piFinset A) : Integrable (F b) :=
    actualDisjoinedIndexedIntegrable G smooth v _ (hDisj b hb)
  have hsum (x : Fin k→Space) :
      (∏ i,f i (x i))*G k x v=∑ b∈Fintype.piFinset A,F b x := by
    have hf (i : Fin k) : f i (x i)=∑ j∈A i,g i j (x i) := by
      rw [hfSum i]
      simp
    simp only [hf,Finset.prod_univ_sum,Finset.sum_mul,F]
  rw [hW,actualValueOfIndexed G v f]
  calc
    _ = ∑ b∈Fintype.piFinset A,∫ x,F b x := by
      apply Finset.sum_congr rfl
      exact hterm
    _ = ∫ x,∑ b∈Fintype.piFinset A,F b x := (integral_finset_sum _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (hsum x).symm

theorem actualGlobalChartRead (o : Ops V) (K : Points V)
    (W : Word V→ℂ) (law : SmearedLaws W)
    (overlap : ∀ k (x : Fin k→Space) (n m : UnitDirection),
      strictTime (directionChart n x)→strictTime (directionChart m x)→
      actualLocalKernel o K n x=actualLocalKernel o K m x)
    (smooth : ∀ k v,ContDiffOn ℝ ∞
      (fun x=>actualPatchedKernel o K k x v) {x | Function.Injective x})
    (localRead : ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test),
      Disjoined (word v g)→
      (∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→
        strictTime (directionChart n x))→
      W (word v g)=∫ x : Fin k→Space,(∏ i,g i (x i))*actualLocalKernel o K n x v) :
    ∀ w,Disjoined w→W w=value (actualPatchedKernel o K) w := by
  intro w hw
  let v (i : Fin w.length) := (w.get i).1
  let f (i : Fin w.length) := (w.get i).2
  have h : word v f=w := by
    change (List.ofFn fun i=>((w.get i).1,(w.get i).2))=w
    simpa only [Prod.eta] using List.ofFn_get w
  have hwd : Disjoined (word v f) := by rw [h]; exact hw
  rw [←h]
  exact actualGlobalIndexedChartRead o K W law overlap smooth localRead v f hwd

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCompactChartRadius
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualLocalToPatchedIntegral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualGlobalIndexedChartRead
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualGlobalChartRead

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Matrix Complex MeasureTheory Filter Metric TargetReconstruction.Periodic
open TargetReconstruction.Periodic.Chain TargetReconstruction.Periodic.Chain.Broad
open TargetReconstruction.Words
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The product support contains the product of genuine one-slot
supports. This uses only finite product topology and the actual
tensor density, not an independent choice of joint profile. -/
theorem actualTensorSupportProduct {k : ℕ} (g : Fin k→Test)
    (ρ : (Fin k→Space)→ℝ)
    (factor : ∀ y,(∏ i,g i (y i))=(ρ y:ℂ))
    (x : Fin k→Space) (hx : ∀ i,x i∈tsupport (g i)) :
    x∈tsupport ρ := by
  classical
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  choose z hz hdist using fun i=>Metric.mem_closure_iff.mp (hx i) ε hε
  refine ⟨z,?_,(dist_pi_lt_iff hε).2 hdist⟩
  change ρ z≠0
  by_contra hzero
  have hp : (∏ i,g i (z i))≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i _=>hz i
  exact hp (by rw [factor z,hzero]; norm_num)

/-- A normalized actual tensor bump wholly within a distinct-time
chart always gives a legal disjoined physical word. Positivity
or nonzero integral excludes an empty individual support. -/
theorem actualTensorBumpDisjoined {k : ℕ} (n : UnitDirection)
    (v : Fin k→V) (g : Fin k→Test) (ρ : (Fin k→Space)→ℝ)
    (hg : ∀ i,HasCompactSupport (g i))
    (factor : ∀ y,(∏ i,g i (y i))=(ρ y:ℂ))
    (mass : (∫ y,ρ y)=1)
    (hsupp : tsupport ρ⊆{y | strictTime (directionChart n y)}) :
    Disjoined (word v g) := by
  classical
  have hn (i : Fin k) : g i≠0 := by
    intro hzero
    have hz : ρ=(fun _=>0) := by
      funext y
      have h := factor y
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzero]; simp)] at h
      exact_mod_cast h.symm
    rw [hz,integral_zero] at mass
    norm_num at mass
  choose a ha using fun i=>Chain.supp_nonempty (hn i)
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact hg i
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hy=>?_
    let z (l : Fin k) : Space := if l=i ∨ l=j then x else a l
    have hz (l : Fin k) : z l∈tsupport (g l) := by
      by_cases hi : l=i
      · subst l; simp [z,hx]
      · by_cases hj : l=j
        · subst l; simp [z,hy]
        · simp [z,hi,hj,ha l]
    have hchart := hsupp (actualTensorSupportProduct g ρ factor z hz)
    have hzu : z i=z j := by simp [z]
    exact hij.ne (hchart (congrArg (fun u=>directionMove n.val u 3) hzu))

/-- Every actual compact chart-supported product has an
integrable local integrand; off-chart contributes locally zero,
while the kernel is smooth on the actual chart. -/
theorem actualLocalChartIntegrable (o : Ops V) (K : Points V)
    (strict : ∀ k v,ContDiffOn ℝ ∞ (fun x=>K k x v) {x | strictTime x})
    {k : ℕ} (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test)
    (hg : ∀ i,HasCompactSupport (g i))
    (hchart : ∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→
      strictTime (directionChart n x)) :
    Integrable (fun x : Fin k→Space=>(∏ i,g i (x i))*actualLocalKernel o K n x v) := by
  classical
  let F (x : Fin k→Space) := (∏ i,g i (x i))*actualLocalKernel o K n x v
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : strictTime (directionChart n x)
    · have hK := (strict k (fun i=>o.rot (directionSpin n,1) (v i))).contDiffAt
        ((strictTime_open k).mem_nhds hx)
      have hG : ContinuousAt (fun y=>actualLocalKernel o K n y v) x :=
        (hK.comp x (directionChart_smooth n).contDiffAt).continuousAt
      have hη : Continuous (fun y : Fin k→Space=>∏ i,g i (y i)) :=
        continuous_finsetProd _ fun i _=>(g i).continuous.comp (continuous_apply i)
      exact hη.continuousAt.mul hG
    · have hn : ∃ i : Fin k,x i∉tsupport (g i) := by
        by_contra hh
        push_neg at hh
        exact hx (hchart x hh)
      obtain ⟨p,hp⟩ := hn
      have he : ∀ᶠ y in 𝓝 x,y p∈(tsupport (g p))ᶜ :=
        (continuous_apply p).continuousAt
          ((isClosed_tsupport (g p)).isOpen_compl.mem_nhds hp)
      apply (continuousAt_const (y:=0)).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      have hz : g p (y p)=0 := image_eq_zero_of_notMem_tsupport hy
      have hpz : (∏ i,g i (y i))=0 := Finset.prod_eq_zero (Finset.mem_univ p) hz
      simp [F,hpz]
  have hs : HasCompactSupport F := by
    let B : Set (Fin k→Space) := Set.pi Set.univ (fun i=>tsupport (g i))
    have hB : IsCompact B := isCompact_pi_infinite hg
    have hsub : Function.support F⊆B := by
      intro x hx
      intro i hi
      apply subset_closure
      intro hzero
      apply hx
      have hz : (∏ j,g j (x j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [F,hz]
    exact hB.of_isClosed_subset isClosed_closure (closure_minimal hsub hB.isClosed)
  exact hc.integrable_of_hasCompactSupport hs

/-- Actual patch overlaps from the full legal local compact
reads alone. Choosing normalized tensor bumps in the intersection
never invokes W on a non-disjoined word. -/
theorem actualOverlapFromFullLocalReads (o : Ops V) (K : Points V)
    (W : Word V→ℂ)
    (strict : ∀ k v,ContDiffOn ℝ ∞ (fun x=>K k x v) {x | strictTime x})
    (localRead : ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test),
      Disjoined (word v g)→
      (∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→
        strictTime (directionChart n x))→
      W (word v g)=∫ x : Fin k→Space,(∏ i,g i (x i))*actualLocalKernel o K n x v) :
    ∀ k (x : Fin k→Space) (n m : UnitDirection),
      strictTime (directionChart n x)→strictTime (directionChart m x)→
      actualLocalKernel o K n x=actualLocalKernel o K m x := by
  apply actualChartOverlapFromReads o K strict
  intro k x n m v hn hm s hs
  let sn : Set (Fin k→Space) := {y | strictTime (directionChart n y)}
  let sm : Set (Fin k→Space) := {y | strictTime (directionChart m y)}
  have hsn : sn∈𝓝 x := ((strictTime_open k).preimage
    (directionChart_smooth n).continuous).mem_nhds hn
  have hsm : sm∈𝓝 x := ((strictTime_open k).preimage
    (directionChart_smooth m).continuous).mem_nhds hm
  obtain ⟨g,ρ,hg,hρ,hpos,hzero,hnorm,hsupp,hfactor⟩ :=
    actualCompactTensorBump x (s∩sn∩sm) (inter_mem (inter_mem hs hsn) hsm)
  have hcn (y : Fin k→Space) (hy : ∀ i,y i∈tsupport (g i)) :
      strictTime (directionChart n y) := (hsupp (actualTensorSupportProduct g ρ hfactor y hy)).1.2
  have hcm (y : Fin k→Space) (hy : ∀ i,y i∈tsupport (g i)) :
      strictTime (directionChart m y) := (hsupp (actualTensorSupportProduct g ρ hfactor y hy)).2
  have hdis := actualTensorBumpDisjoined n v g ρ hg hfactor hnorm
    (fun y hy=>(hsupp hy).1.2)
  have hen := actualLocalChartIntegrable o K strict n v g hg hcn
  have hem := actualLocalChartIntegrable o K strict m v g hg hcm
  have hrn := localRead k n v g hdis hcn
  have hrm := localRead k m v g hdis hcm
  have hFn (p : UnitDirection) :
      (fun y : Fin k→Space=>(∏ i,g i (y i))*actualLocalKernel o K p y v)=
        (fun y=>ρ y • actualLocalKernel o K p y v) := by
    funext y
    rw [hfactor y,Complex.real_smul]
  rw [hFn n] at hen hrn
  rw [hFn m] at hem hrm
  refine ⟨ρ,hρ,hpos,?_,hnorm,hen,hem,hrn.symm.trans hrm⟩
  intro y hy
  apply hzero
  intro h
  exact hy h.1.1

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTensorSupportProduct
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualTensorBumpDisjoined
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualOverlapFromFullLocalReads
