import SelectedSector.CompactMatrix

/-! Exact comparison of the closed vacuum spans of bounded positive
time matrices and of compact real-time fields. No purity assumption. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S) (Ω : S.resolution.smooth)

def HeatReach (M : ι → OriginalU06HeatFamily851 S) (Ω : H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → Ω ∈ K →
    (∀ x : Momentum, ∀ u ∈ K, S.move x u ∈ K) →
    (∀ i t, 0 < t → ∀ u ∈ K, (M i).matrix t u ∈ K) → K = ⊤

variable {K : Submodule ℂ H} (hc : IsClosed (K : Set H))
    (hx : ∀ x : Momentum, ∀ u ∈ K, S.move x u ∈ K)
    (hm : ∀ i n, ∀ u ∈ K, (M i).matrix (originalWordHeatTime851 n) u ∈ K)
include hc hx hm

theorem hot_mem (i : ι) (n : ℕ) (f : SpaceTest) {v : H} (hv : v ∈ K) :
    hot (M i) (originalWordHeatTime851 n) f v ∈ K := by
  have h (x : Momentum) : f x • S.transport x ((M i).matrix (originalWordHeatTime851 n)) v ∈ K :=
    K.smul_mem _ (hx x _ (hm i n _ (hx (-x) v hv)))
  suffices ht : hot (M i) (originalWordHeatTime851 n) f v ∈ Kᗮᗮ by
    rw [Submodule.orthogonal_orthogonal_eq_closure] at ht
    exact (show closure (K:Set H) ⊆ K from hc.closure_subset_iff.mpr (subset_refl _)) ht
  intro u hu
  rw [hot,←integral_inner (hot_integrable _ _ _ _)]
  exact (integral_congr_ae (g:=fun _ => (0:ℂ)) (Eventually.of_forall fun x =>
    Submodule.inner_left_of_mem_orthogonal (h x) hu)).trans (integral_zero _ _)

theorem compactSpan_le (hΩ : (Ω:H) ∈ K) : compactSpan M Ω ≤ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  have h (n : ℕ) : heatChain M (fun _ => n) Ω l ∈ K := by
    induction l with
    | nil => exact hΩ
    | cons b l ih => exact hot_mem M hc hx hm b.i n b.f ih
  exact hc.mem_of_tendsto (heatChain_same M l Ω) (Eventually.of_forall h)

omit hc hx hm in
theorem compact_dense_reach (hd : Dense (compactSpan M Ω : Set H)) : HeatReach M Ω := by
  intro Y hY hΩ hu ha
  have hi := compactSpan_le M Ω hY hu (fun i n => ha i _ (originalWordHeatTime_pos851 n)) hΩ
  exact top_unique (fun v _ => closure_minimal hi hY (hd v))

variable (adj : ∀ i, ∃ B : OriginalU06HeatFamily851 S, ∀ t : ℝ, 0 < t →
  ∀ x y : H, ⟪x,B.matrix t y⟫_ℂ = conj ⟪y,(M i).matrix t x⟫_ℂ)

omit hc hx hm in
include adj in
theorem heatReach_iff (hΩ : S.cut 0 Ω = Ω) :
    HeatReach M Ω ↔ Dense (compactSpan M Ω : Set H) := by
  refine ⟨fun h => Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_,compact_dense_reach M Ω⟩
  apply h _ (compactSpan M Ω).isClosed_topologicalClosure
  · exact (compactSpan M Ω).le_topologicalClosure (Submodule.subset_span ⟨[],rfl⟩)
  · exact fun x _ hu => compact_read M Ω hΩ hu (translationWave_bounded (splitPosition x))
  · exact fun i _ ht _ hu => compact_matrix M Ω adj hΩ i ht hu

#print axioms XuGap.SelectedSector.HeatReach
#print axioms XuGap.SelectedSector.hot_mem
#print axioms XuGap.SelectedSector.compactSpan_le
#print axioms XuGap.SelectedSector.compact_dense_reach
#print axioms XuGap.SelectedSector.heatReach_iff
end XuGap.SelectedSector
