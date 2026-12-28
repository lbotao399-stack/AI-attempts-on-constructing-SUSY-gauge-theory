import XuGap.ActualSpatialMatrixEntire
import XuGap.ActualTimeMatrix
import XuGap.ActualBoundaryUniqueness
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
theorem actualEntireRealInterval_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ → f (s:ℂ)=0) :
    f=0 := by
  have hcl : (0:ℂ) ∈ closure ({z : ℂ | f z=(0:ℂ)} \ {0}) := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    let s := min (δ/2) (ε/2)
    have hs : 0<s := lt_min (by positivity) (by positivity)
    have hsδ : s<δ := (min_le_left _ _).trans_lt (by linarith)
    have hsε : s<ε := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨(s:ℂ),⟨hzero s (by linarith) hsδ,?_⟩,?_⟩
    · simpa using hs.ne'
    · simpa [dist_eq_norm,norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg hs.le] using hsε
  have hA : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  exact funext fun z => hA.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
    isPreconnected_univ (mem_univ (0:ℂ)) hcl (mem_univ z)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualTimeMatrix_real_zero (E : ℝ) (he : 0≤E) (B : H →L[ℂ] H) (x y : H)
    (hx : T.cut E x=x) (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ →
      ⟪y,T.U (s • coordinateAxis 0) (B (T.U ((-s) • coordinateAxis 0) x))⟫_ℂ=0) :
    ∀ s : ℝ, ⟪y,T.U (s • coordinateAxis 0) (B (T.U ((-s) • coordinateAxis 0) x))⟫_ℂ=0 := by
  intro s
  rw [← actualTimeMatrix_real T E he B x y hx s]
  apply actualBoundaryUniqueness_real _ (-δ) δ (by linarith)
    (actualTimeMatrix_continuous T E he B x y) (actualTimeMatrix_holomorphic T E he B x y)
  intro t ht ht'
  rw [actualTimeMatrix_real T E he B x y hx]
  exact hzero t ht ht'

omit [CompleteSpace H] in
theorem actualSpatialMatrix_real_zero (j : Fin 4) (E R : ℝ) (he : 0≤E) (hr : 0≤R)
    (B : H →L[ℂ] H) (x y : H) (hx : T.cut E x=x)
    (hTransfer : ∀ v : H, T.cut R (B (T.cut E v))=B (T.cut E v))
    (δ : ℝ) (hδ : 0<δ)
    (hzero : ∀ s : ℝ, -δ<s → s<δ →
      ⟪y,T.U (s • coordinateAxis j) (B (T.U ((-s) • coordinateAxis j) x))⟫_ℂ=0) :
    ∀ s : ℝ, ⟪y,T.U (s • coordinateAxis j) (B (T.U ((-s) • coordinateAxis j) x))⟫_ℂ=0 := by
  have h := actualEntireRealInterval_zero _ (actualSpatialAnalyticMatrix_entire T j E R he hr B x y) δ hδ
    (fun s hs hs' => by rw [actualSpatialAnalyticMatrix_real T j E R he hr B x y hx hTransfer]; exact hzero s hs hs')
  intro s
  rw [← actualSpatialAnalyticMatrix_real T j E R he hr B x y hx hTransfer,h]
  rfl
#print axioms XuGap.actualEntireRealInterval_zero
#print axioms XuGap.actualTimeMatrix_real_zero
#print axioms XuGap.actualSpatialMatrix_real_zero
end XuGap
