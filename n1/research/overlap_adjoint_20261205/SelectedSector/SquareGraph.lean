import SelectedSector.CutSquare

/-! Reverse inclusion for the graph square. Convergence of the
vectors and their second images forces convergence of the first
images by symmetry. This also proves the smooth graph core property
for the squared operator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

theorem square_bound (u : WeylPair) (v : S.resolution.smooth) :
    ‖(hermitian Z u).act v‖^2 ≤ ‖v‖ * ‖(hermitian Z u).act ((hermitian Z u).act v)‖ := by
  have h := (hermitian Z u).formal v ((hermitian Z u).act v)
  change (‖((hermitian Z u).act v:H)‖^2 : ℝ) ≤ _
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),h]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem middle_limit (u : WeylPair) (v : ℕ → S.resolution.smooth) {x z : H}
    (h₁ : Tendsto (fun n => (v n:H)) atTop (𝓝 x))
    (h₂ : Tendsto (fun n => ((hermitian Z u).act ((hermitian Z u).act (v n)):H)) atTop (𝓝 z)) :
    ∃ y, Tendsto (fun n => ((hermitian Z u).act (v n):H)) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := Metric.cauchySeq_iff.mp h₁.cauchySeq ε hε
  obtain ⟨b,hb⟩ := Metric.cauchySeq_iff.mp h₂.cauchySeq ε hε
  refine ⟨max a b,fun n hn m hm => ?_⟩
  have h := ha n (le_of_max_le_left hn) m (le_of_max_le_left hm)
  have k := hb n (le_of_max_le_right hn) m (le_of_max_le_right hm)
  rw [dist_eq_norm] at h k ⊢
  have hh := square_bound Z u (v n - v m)
  simp only [map_sub,Submodule.norm_coe,Submodule.coe_sub] at hh h k ⊢
  have hp := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h.le k (norm_nonneg _) hε
  by_contra! he
  apply (not_le_of_gt hp)
  rw [sq] at hh
  exact (mul_self_le_mul_self hε.le he).trans hh

theorem square_graph (u : WeylPair) (x z : H) :
    (∃ y, ((hermitian Z u).closure S.resolution.dense).Rel x y ∧
      ((hermitian Z u).closure S.resolution.dense).Rel y z) ↔
    ∀ {e : ℝ}, 0 ≤ e → (2:ℂ) • S.rayMoment e u x = S.cut e z := by
  constructor
  · rintro ⟨y,h,k⟩ e he
    exact square_cut_forward Z u h k he
  intro h
  let v := fun n : ℕ => Z.energy.core (Nat.cast_nonneg (α:=ℝ) n) x
  have h₁ : Tendsto (fun n => (v n:H)) atTop (𝓝 x) := S.cut_tendsto x
  have h₂ : Tendsto (fun n => ((hermitian Z u).act ((hermitian Z u).act (v n)):H))
      atTop (𝓝 z) := by
    apply (S.cut_tendsto z).congr'
    exact Eventually.of_forall fun n => ((cut_square Z u (Nat.cast_nonneg n) x).trans
      (h (Nat.cast_nonneg n))).symm
  obtain ⟨y,hy⟩ := middle_limit Z u v h₁ h₂
  exact ⟨y,FieldGraph.limit_pair _ h₁ hy (fun n => (hermitian Z u).closure_act _ (v n)),
    FieldGraph.limit_pair _ hy h₂ (fun n =>
      (hermitian Z u).closure_act _ ((hermitian Z u).act (v n)))⟩

#print axioms XuGap.SelectedSector.square_bound
#print axioms XuGap.SelectedSector.middle_limit
#print axioms XuGap.SelectedSector.square_graph
end XuGap.SelectedSector
