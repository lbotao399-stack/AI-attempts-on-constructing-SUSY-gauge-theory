import TargetBroadMotion.ActualHalfDisjoinedFinitePartition432
import TargetReconstruction.Periodic.EnergySplit
import TargetReconstruction.Periodic.ChainLinks

/-! Actual prepoint continuity for EVERY fixed compact disjoint
word. Use one finite support-contained split of the original tests,
not repartitioning on each translation. Finite partition cutoffs
produce one literal multilinear same-W read on their separated
outer unions, and the actual small-word continuity theorem pays
each retained finite tuple. No point kernel or time ordering. -/
namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper Metric TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain TargetReconstruction.Words
open scoped Topology ContDiff SchwartzMap ComplexConjugate BigOperators
noncomputable section
variable {V α : Type} [AddCommGroup V] [Module ℂ V] {W : Word V→ℂ}

theorem sumSupportSubset {I : Type} (A : Finset I) (f : I→Test) {K : Set Space}
    (hc : IsClosed K) (hs : ∀ i∈A,tsupport (f i)⊆K) :
    tsupport (∑ i∈A,f i : Test)⊆K := by
  refine closure_minimal ?_ hc
  intro x hx
  by_contra hn
  apply hx
  exact (_root_.sum_apply _ _ _).trans (Finset.sum_eq_zero fun i hi=>
    image_eq_zero_of_notMem_tsupport (fun h=>hn (hs i hi h)))

theorem shiftFinsetSum {I : Type} (A : Finset I) (f : I→Test) (a : Space) :
    shift a (∑ i∈A,f i)=∑ i∈A,shift a (f i) := by
  ext1 x
  simp [shift_apply]

theorem arbitraryWordShiftTendsto {k : ℕ} {ℓ δ : ℝ}
    (hℓ : 0<ℓ) (hδ : 0<δ)
    (law : SmearedLaws W) (C : Constants V)
    (bound : ∀ κ c w,InCells ℓ κ c w→‖W w‖≤C.factors κ c w)
    (v : Fin k→V) (f : Fin k→Test)
    (hc : ∀ i,HasCompactSupport (f i))
    (sep : ∀ i j,i≠j→∀ x∈tsupport (f i),∀ y∈tsupport (f j),δ≤dist x y)
    (a : α→Fin k→Space) (l : Filter α)
    (ha : ∀ i,Tendsto (fun t=>a t i) l (𝓝 0)) :
    Tendsto (fun t=>W (word v (fun i=>shift (a t i) (f i)))) l
      (𝓝 (W (word v f))) := by
  classical
  let ρ := min (δ/8) (ℓ/(8*((k:ℝ)+1)))
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρδ : ρ≤δ/8 := min_le_left _ _
  have hρℓ : ρ≤ℓ/(8*((k:ℝ)+1)) := min_le_right _ _
  have hq : (k+1)*(4*ρ)≤ℓ := by
    have hp := (le_div_iff₀ (show 0<8*((k:ℝ)+1) by positivity)).mp hρℓ
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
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
    dsimp only [A]
    rw [sumg i,Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _=>?_
    by_cases h : g i j=0 <;> simp [h]
  let K (i : Fin k) : Set Space := ⋃ j∈A i,closedBall (y i j) ρ
  let K' (i : Fin k) : Set Space := ⋃ j∈A i,closedBall (y i j) (ρ/2)
  have hK (i : Fin k) : IsCompact (K i) :=
    (A i).isCompact_biUnion fun _ _=>isCompact_closedBall _ _
  have hK' (i : Fin k) : IsClosed (K' i) :=
    isClosed_biUnion_finset fun _ _=>isClosed_closedBall
  have hKsep (i j : Fin k) (hij : i≠j) : Disjoint (K i) (K j) := by
    refine Set.disjoint_left.2 fun x hx hx'=>?_
    have hx1 : ∃ p∈A i,x∈closedBall (y i p) ρ := by
      simpa only [K,Set.mem_iUnion,exists_prop] using hx
    have hx2 : ∃ q∈A j,x∈closedBall (y j q) ρ := by
      simpa only [K,Set.mem_iUnion,exists_prop] using hx'
    obtain ⟨p,hp,hxp⟩ := hx1
    obtain ⟨q,hq,hxq⟩ := hx2
    have hd := sep i j hij _ ((hg i p).1 (hy i p hp)) _ ((hg j q).1 (hy j q hq))
    have h1 := mem_closedBall.mp hxp
    have h2 := mem_closedBall.mp hxq
    rw [dist_comm] at h1
    linarith [dist_triangle (y i p) x (y j q)]
  choose T hT hOne using fun i=>finiteBallCutoff (A i) (y i) hρ
  obtain ⟨L,hL⟩ := multilinear_sets law v K hK hKsep T hT
  have hread (z : Fin k→Test) (hz : ∀ i,tsupport (z i)⊆K' i) :
      L z=W (word v z) := by
    rw [hL,show (fun j=>T j (z j))=z from funext fun j=>hOne j _ (hz j)]
  have hnear : ∀ᶠ t in l,∀ i,‖a t i‖≤ρ/4 := by
    refine eventually_all.mpr fun i=>?_
    have h := (continuous_norm.tendsto (0:Space)).comp (ha i)
    exact (h.eventually (Iio_mem_nhds (show ‖(0:Space)‖<ρ/4 by simp; positivity))).mono
      fun _ ht=>le_of_lt ht
  have hpieceBase (i : Fin k) (j : Fin (n i)) (hj : j∈A i) :
      tsupport (g i j)⊆K' i := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨j,Set.mem_iUnion.2 ⟨hj,
      closedBall_subset_closedBall (by linarith) (hpiece i j hj hx)⟩⟩
  have hpieceShift (t : α) (ht : ∀ i,‖a t i‖≤ρ/4) (i : Fin k)
      (j : Fin (n i)) (hj : j∈A i) :
      tsupport (shift (a t i) (g i j))⊆K' i := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨j,Set.mem_iUnion.2 ⟨hj,shiftedInnerBall (hpiece i j hj) (ht i) hx⟩⟩
  have hbase (i : Fin k) : tsupport (f i)⊆K' i := by
    rw [hfSum i]
    exact sumSupportSubset _ _ (hK' i) (hpieceBase i)
  have hshift (t : α) (ht : ∀ i,‖a t i‖≤ρ/4) (i : Fin k) :
      tsupport (shift (a t i) (f i))⊆K' i := by
    rw [hfSum i,shiftFinsetSum]
    exact sumSupportSubset _ _ (hK' i) (hpieceShift t ht i)
  have hlBase : L f=∑ b∈Fintype.piFinset A,L (fun i=>g i (b i)) := by
    rw [show f=(fun i=>∑ j∈A i,g i j) from funext hfSum]
    exact L.map_sum_finset g A
  have hlShift (t : α) :
      L (fun i=>shift (a t i) (f i))=
        ∑ b∈Fintype.piFinset A,L (fun i=>shift (a t i) (g i (b i))) := by
    rw [show (fun i=>shift (a t i) (f i))=(fun i=>∑ j∈A i,shift (a t i) (g i j)) from
      funext fun i=>by rw [hfSum i,shiftFinsetSum]]
    exact L.map_sum_finset (fun i j=>shift (a t i) (g i j)) A
  have term (b : ∀ i,Fin (n i)) (hb : b∈Fintype.piFinset A) :
      Tendsto (fun t=>L (fun i=>shift (a t i) (g i (b i)))) l (𝓝 (L (fun i=>g i (b i)))) := by
    have hm (i : Fin k) : b i∈A i := Fintype.mem_piFinset.mp hb i
    have far (i j : Fin k) (hij : i≠j) : 2*ρ+δ/2≤dist (y i (b i)) (y j (b j)) := by
      have h := sep i j hij _ ((hg i (b i)).1 (hy i (b i) (hm i))) _
        ((hg j (b j)).1 (hy j (b j) (hm j)))
      linarith
    have hlocal := smallWordShiftTendsto hℓ hρ (by positivity : 0<δ/2) hq law C bound
      (fun i=>y i (b i)) v (fun i=>g i (b i)) far (fun i=>hpiece i (b i) (hm i)) a l ha
    rw [←hread _ (fun i=>hpieceBase i (b i) (hm i))] at hlocal
    apply Tendsto.congr' _ hlocal
    filter_upwards [hnear] with t ht
    exact (hread _ (fun i=>hpieceShift t ht i (b i) (hm i))).symm
  have hs := tendsto_finsetSum (Fintype.piFinset A) term
  rw [←hlBase,hread f hbase] at hs
  apply Tendsto.congr' _ hs
  filter_upwards [hnear] with t ht
  rw [←hlShift,hread _ (hshift t ht)]

end
end TargetReconstruction.Periodic.Chain.Broad
