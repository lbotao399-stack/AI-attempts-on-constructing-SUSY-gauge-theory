import XuGap.ActualFiniteBandUltralimitStrong
/- Literal componentwise scaled cutoffs: nested self-adjoint projections
with strong exhaustion. These auxiliary cuts are NOT claimed to be the
spectral projection of the limiting translation group at a boundary atom.
Independent concatenated pinned Lean4.19 trust-zero EXIT0/no warnings. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

theorem scaledCut_nested {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hLM : L ≤ M) :
    scaledCut U S e he L hL * scaledCut U S e he M hM =
      scaledCut U S e he L hL := by
  apply hilbert_ext_embed
  intro u
  unfold scaledCut
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.cut (e n*L) (S.cut (e n*M) (u.seq.val n)) = S.cut (e n*L) (u.seq.val n)
  rw [← ContinuousLinearMap.mul_apply,S.nested (mul_le_mul_of_nonneg_left hLM (he n))]

theorem scaledCut_nested_reverse {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hLM : L ≤ M) :
    scaledCut U S e he M hM * scaledCut U S e he L hL =
      scaledCut U S e he L hL := by
  apply hilbert_ext_embed
  intro u
  unfold scaledCut
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.cut (e n*M) (S.cut (e n*L) (u.seq.val n)) = S.cut (e n*L) (u.seq.val n)
  rw [← ContinuousLinearMap.mul_apply,S.nested_reverse_actual (mul_le_mul_of_nonneg_left hLM (he n))]

theorem scaledCut_hermitian (L : ℝ) (hL : 0 ≤ L) (x y : Hilbert U S e he) :
    ⟪scaledCut U S e he L hL x,y⟫_ℂ = ⟪x,scaledCut U S e he L hL y⟫_ℂ := by
  induction x,y using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (((scaledCut U S e he L hL).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((scaledCut U S e he L hL).continuous.comp continuous_snd))
  | ih u v =>
    change ⟪scaledCut U S e he L hL (embed U S e he u),embed U S e he v⟫_ℂ =
      ⟪embed U S e he u,scaledCut U S e he L hL (embed U S e he v)⟫_ℂ
    unfold scaledCut
    rw [mapHilbert_embed,mapHilbert_embed,embed_inner,embed_inner]
    change actualUltraLimit U (fun n => ⟪S.cut (e n * L) (u.seq.val n), v.seq.val n⟫_ℂ) =
      actualUltraLimit U (fun n => ⟪u.seq.val n,S.cut (e n * L) (v.seq.val n)⟫_ℂ)
    congr 1
    funext n
    exact (S.cut_band (e n*L)).hermitian _ _

theorem scaledCut_exhaust (x : Hilbert U S e he) :
    Tendsto (fun n : ℕ => scaledCut U S e he n (Nat.cast_nonneg n) x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,hu⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x
    (show 0 < ε/2 by positivity)
  obtain ⟨L,C,hL,hfix,hC⟩ := u.seq.property
  have hlarge : ∀ᶠ n : ℕ in atTop, L ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)
  filter_upwards [hlarge] with n hn
  have hu' (i : ℕ) : S.cut (e i*(n:ℝ)) (u.seq.val i) = u.seq.val i := by
    rw [← hfix i,← ContinuousLinearMap.mul_apply,
      S.nested_reverse_actual (mul_le_mul_of_nonneg_left hn (he i)),hfix i]
  have hfix' := scaledCut_fixed_embed U S e he n (Nat.cast_nonneg n) u hu'
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  have hs : scaledCut U S e he n (Nat.cast_nonneg n) x - x =
      scaledCut U S e he n (Nat.cast_nonneg n) (x - embed U S e he u) -
        (x - embed U S e he u) := by rw [map_sub,hfix']; abel
  rw [hs]
  have hux : ‖x - embed U S e he u‖ < ε/2 := by
    simpa only [dist_eq_norm] using hu
  refine (norm_sub_le _ _).trans_lt ?_
  have hbound := scaledCut_bound U S e he n (Nat.cast_nonneg n) (x - embed U S e he u)
  linarith


#print axioms XuGap.ActualUltraPreHilbert.scaledCut_nested
#print axioms XuGap.ActualUltraPreHilbert.scaledCut_nested_reverse
#print axioms XuGap.ActualUltraPreHilbert.scaledCut_hermitian
#print axioms XuGap.ActualUltraPreHilbert.scaledCut_exhaust
end ActualUltraPreHilbert
end XuGap
