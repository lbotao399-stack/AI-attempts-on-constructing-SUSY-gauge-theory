import XuGap.ActualOriginalPoincareFiber

/-! A boost-fixed finite scalar spectral measure lives on a null
hyperplane. Two opposite boosts suffice for the vacuum energy. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem null_scale (n : Spatial) (hn : ‖n‖ = 1) (p : FourMomentum) :
    (rapidityMap n 2 p).1 - ⟪(rapidityMap n 2 p).2,n⟫_ℝ = 2 * (p.1 - ⟪p.2,n⟫_ℝ) := by
  unfold rapidityMap
  dsimp only
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
  ring

theorem null_fixed (A : LorentzAction S L) (v : H)
    (h : ∀ a, (A.motion a).W v = v) (n : Spatial) (hn : ‖n‖ = 1) :
    ∀ᵐ p ∂S.μ v, p.1 = ⟪p.2,n⟫_ℝ := by
  letI := S.finite v
  obtain ⟨a,ha⟩ := A.boost n hn 2 (by norm_num)
  let g := A.momentum a
  have hg : Measurable g := (A.motion a).continuous.measurable
  have hp : (S.μ v).map g = S.μ v := by
    ext s hs
    rw [Measure.map_apply hg hs]
    exact ((A.motion a).push hs v).symm.trans (by rw [h a])
  let f := fun p : FourMomentum => Real.exp (-|p.1 - ⟪p.2,n⟫_ℝ|)
  have hf : Measurable f :=
    (continuous_fst.sub (continuous_snd.inner (𝕜:=ℝ) continuous_const)).abs.neg.rexp.measurable
  have hi (b : FourMomentum → FourMomentum) (hb : Measurable b) :
      Integrable (fun p => f (b p)) (S.μ v) := by
    apply (integrable_const (μ:=S.μ v) (1:ℝ)).mono' (hf.comp hb).aestronglyMeasurable
    filter_upwards with p
    change ‖Real.exp _‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (abs_nonneg _)
  have hs (p : FourMomentum) : |(g p).1 - ⟪(g p).2,n⟫_ℝ| = 2 * |p.1 - ⟪p.2,n⟫_ℝ| := by
    dsimp only [g]
    rw [ha,null_scale n hn,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (fun p => f (g p)) =ᵐ[S.μ v] f := by
    refine (integral_eq_iff_of_ae_le (hi g hg) (hi id measurable_id) ?_).mp ?_
    · filter_upwards with p
      change Real.exp _ ≤ Real.exp (-|p.1 - ⟪p.2,n⟫_ℝ|)
      rw [Real.exp_le_exp,hs]
      linarith [abs_nonneg (p.1 - ⟪p.2,n⟫_ℝ)]
    · rw [←integral_map hg.aemeasurable hf.aestronglyMeasurable,hp]
      rfl
  filter_upwards [he] with p hpe
  have hh := neg_injective (Real.exp_injective hpe)
  rw [hs] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))

theorem boost_ground (A : LorentzAction S L) (v : H)
    (h : ∀ a, (A.motion a).W v = v) : S.cut 0 v = v := by
  obtain ⟨n,hn,_⟩ := spatial_axis 0
  have h0 : ∀ᵐ p ∂S.μ v, p.1 = 0 := by
    filter_upwards [null_fixed A v h n hn,null_fixed A v h (-n) (by rw [norm_neg,hn])]
      with p hp hq
    rw [inner_neg_right] at hq
    linarith
  have hc : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have he : ‖S.read (fun p => energySymbol 0 p - 1) v‖^2 = 0 := by
    rw [S.square ((energySymbol_bounded 0).diff hc)]
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [h0] with p hp
    simp [energySymbol,hp]
  rw [S.sub (energySymbol_bounded _) hc,S.one,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

#print axioms XuGap.SelectedSector.null_scale
#print axioms XuGap.SelectedSector.null_fixed
#print axioms XuGap.SelectedSector.boost_ground
end XuGap.SelectedSector
