import ChargeLimit.LocalPoly
import ChargeLimit.PhysicalSpectrum

/-! A bounded sequence of images of strongly converging domain vectors
converges weakly if the operator has a domain adjoint. The limit depends
only on the original limiting vector. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} {A D : Op T} {v : T.H} {u : ℕ → T.domain} {C : ℝ}

lemma weak_dense (W : SectorBase T) {z : ℕ → T.H} {y : T.H}
    (hb : ∀ n, ‖z n‖ ≤ C)
    (h : ∀ p : T.domain, Tendsto (fun n => ⟪z n,(p:T.H)⟫_ℂ) atTop (𝓝 ⟪y,(p:T.H)⟫_ℂ))
    (w : T.H) : Tendsto (fun n => ⟪z n,w⟫_ℂ) atTop (𝓝 ⟪y,w⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := C+‖y‖+1
  have hC := (norm_nonneg _).trans (hb 0)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨p,hp,hd⟩ := (domain_dense W).exists_dist_lt w (div_pos (half_pos hε) hK)
  rw [dist_eq_norm] at hd
  filter_upwards [Metric.tendsto_nhds.mp (h ⟨p,hp⟩) _ (half_pos hε)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have ht : ⟪z n,w⟫_ℂ-⟪y,w⟫_ℂ =
      ⟪z n,p⟫_ℂ-⟪y,p⟫_ℂ + ⟪z n-y,w-p⟫_ℂ := by
    simp only [inner_sub_right,inner_sub_left]
    ring
  rw [ht]
  have hh : ‖z n-y‖ ≤ K := (norm_sub_le _ _).trans (by unfold K; linarith [hb n])
  have he := (norm_inner_le_norm (𝕜:=ℂ) (z n-y) (w-p)).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add hn (he.trans_lt ((lt_div_iff₀' hK).mp hd))).trans_eq (add_halves ε))

def Image (D : Op T) (v y : T.H) : Prop :=
  ∀ p : T.domain, ⟪y,(p:T.H)⟫_ℂ = ⟪v,(D p:T.H)⟫_ℂ

lemma Image.unique (W : SectorBase T) {x y : T.H} (hx : Image D v x) (hy : Image D v y) : x = y :=
  (domain_dense W).eq_of_inner_left ℂ fun p hp => (hx ⟨p,hp⟩).trans (hy ⟨p,hp⟩).symm

lemma weak_image (W : SectorBase T) (ha : Adj A D)
    (ht : Tendsto (fun n => (u n:T.H)) atTop (𝓝 v)) (hb : ∀ n, ‖(A (u n):T.H)‖ ≤ C)
    {y : T.H} (hy : Image D v y) (w : T.H) :
    Tendsto (fun n => ⟪(A (u n):T.H),w⟫_ℂ) atTop (𝓝 ⟪y,w⟫_ℂ) := by
  refine weak_dense W hb (fun p => ?_) w
  simp only [ha.symm _ _,hy p]
  exact ht.inner tendsto_const_nhds

lemma exists_image (W : SectorBase T) (ha : Adj A D)
    (ht : Tendsto (fun n => (u n:T.H)) atTop (𝓝 v)) (hb : ∀ n, ‖(A (u n):T.H)‖ ≤ C) :
    ∃ y, Image D v y := by
  let f := (innerSL ℂ v).toLinearMap.comp (T.domain.subtype.comp D)
  have he (p : T.domain) : ‖f p‖ ≤ C * ‖p‖ := by
    have h : Tendsto (fun n => ⟪(A (u n):T.H),(p:T.H)⟫_ℂ) atTop (𝓝 (f p)) := by
      simp only [ha.symm _ _]
      exact ht.inner tendsto_const_nhds
    exact le_of_tendsto h.norm (Eventually.of_forall fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
  have hd : DenseRange T.domain.subtypeL := (domain_dense W).mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
  let g := f.mkContinuous C he
  refine ⟨(InnerProductSpace.toDual ℂ T.H).symm (g.extend T.domain.subtypeL),fun p => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact g.extend_eq hd T.domain.subtypeₗᵢ.isometry.isUniformInducing p

end ChargeLimit.Vacua
