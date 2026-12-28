import XuGap.ActualFiniteBandUltralimitTranslation
import XuGap.ScaledWaves
/- Independently replayed concatenated pinned Lean4.19 trust-zero EXIT0,
no warnings, all printed declarations standard allowed logic axioms.
Literal uniform finite-band phase bound and strong continuity on the
finite-band ultralimit completion. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
section Phase
theorem actual_timePhase_sub_one (z : ℝ) : ‖timePhase 1 z - 1‖ ≤ 2*‖z‖ := by
  by_cases hz : z = 0
  · simp [hz,timePhase]
  · have h := phaseSlope_le z 1
    rw [phaseSlope,mul_one,if_neg hz,norm_div,Complex.norm_real,div_le_iff₀ (norm_pos_iff.mpr hz)] at h
    exact h

theorem actual_phase_bound (x p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
    ‖x.1 * p.1 + ⟪x.2,p.2⟫_ℝ‖ ≤ 2*‖x‖*p.1 := by
  have hp0 : 0 ≤ p.1 := (norm_nonneg _).trans hp
  have h1 : ‖x.1 * p.1‖ ≤ ‖x‖ * p.1 := by
    rw [norm_mul,Real.norm_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_right (norm_fst_le x) hp0
  have h2 : ‖⟪x.2,p.2⟫_ℝ‖ ≤ ‖x‖ * p.1 :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le x) hp (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.actual_scaled_U_change {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (x : FourMomentum) :
    ‖S.U (r⁻¹ • x) * S.cut (r*L) - S.cut (r*L)‖ ≤ 4*L*‖x‖ := by
  have h1 := (translationWave_bounded (r⁻¹ • x)).product (energySymbol_bounded (r*L))
  change ‖S.read (translationWave (r⁻¹ • x)) * S.read (energySymbol (r*L)) -
    S.read (energySymbol (r*L))‖ ≤ _
  rw [← S.mul (translationWave_bounded _) (energySymbol_bounded _),
    ← S.sub h1 (energySymbol_bounded _)]
  apply S.future_cost (h1.diff (energySymbol_bounded _)) (by positivity)
  intro p hp
  by_cases h : p.1 ≤ r*L
  · have hp0 : 0 ≤ p.1 := (norm_nonneg _).trans hp
    have hm : (r⁻¹ • x).1 * p.1 + ⟪(r⁻¹ • x).2,p.2⟫_ℝ =
      r⁻¹ * (x.1 * p.1 + ⟪x.2,p.2⟫_ℝ) := by
      simp [Prod.smul_fst,Prod.smul_snd,inner_smul_left,smul_eq_mul]
      ring
    simp only [energySymbol,if_pos h,mul_one,translationWave,hm]
    refine (actual_timePhase_sub_one _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hb := actual_phase_bound x p hp
    have hlin := mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*‖x‖)))
      (inv_nonneg.mpr hr.le)
    calc
      2 * (r⁻¹ * ‖x.1*p.1 + ⟪x.2,p.2⟫_ℝ‖) ≤
        2 * (r⁻¹ * (2*‖x‖*(r*L))) := mul_le_mul_of_nonneg_left hlin (by norm_num)
      _ = _ := by field_simp; ring
  · simp only [energySymbol,if_neg h,mul_zero,sub_self,norm_zero]
    positivity

end Phase

namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

theorem embed_norm_le_of_pointwise (u : ActualUltraPreHilbert U S e he) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ n, ‖u.seq.val n‖ ≤ C) :
    ‖embed U S e he u‖ ≤ C := by
  have ht := (Complex.continuous_re.tendsto _).comp (ActualBandSeq.tendsto_inner U u.seq u.seq)
  have hh : RCLike.re (ActualBandSeq.limitInner U u.seq u.seq) ≤ C^2 :=
    le_of_tendsto' ht (fun n => by
      change RCLike.re ⟪u.seq.val n,u.seq.val n⟫_ℂ ≤ C^2
      rw [inner_self_eq_norm_sq]
      exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (h n))
  rw [← embed_inner,← norm_sq_eq_re_inner] at hh
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp hh

theorem scaledTranslation_lipschitz_embed (hp : ∀ n, 0 < e n)
    (u : ActualUltraPreHilbert U S e he) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : FourMomentum,
      ‖scaledTranslation U S e he x (embed U S e he u) -
        scaledTranslation U S e he y (embed U S e he u)‖ ≤ C*‖x-y‖ := by
  obtain ⟨L,C,hL,hu,hC⟩ := u.seq.property
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hzero (x : FourMomentum) :
      ‖scaledTranslation U S e he x (embed U S e he u) - embed U S e he u‖ ≤
        (4*L*C)*‖x‖ := by
    unfold scaledTranslation
    rw [mapHilbert_embed,← map_sub]
    apply embed_norm_le_of_pointwise
    · positivity
    · intro n
      change ‖S.U ((e n)⁻¹ • x) (u.seq.val n) - u.seq.val n‖ ≤ _
      have heq : S.U ((e n)⁻¹ • x) (u.seq.val n) - u.seq.val n =
        (S.U ((e n)⁻¹ • x) * S.cut (e n*L) - S.cut (e n*L)) (u.seq.val n) := by
        rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,hu n]
      rw [heq]
      calc
        _ ≤ (4*L*‖x‖)*‖u.seq.val n‖ :=
          ( _ : H →L[ℂ] H).le_of_opNorm_le
            (S.actual_scaled_U_change (hp n) hL x) _
        _ ≤ (4*L*‖x‖)*C := mul_le_mul_of_nonneg_left (hC n) (by positivity)
        _ = _ := by ring
  refine ⟨4*L*C,by positivity,fun x y => ?_⟩
  have hh : scaledTranslation U S e he y
      (scaledTranslation U S e he (x-y) (embed U S e he u) - embed U S e he u) =
      scaledTranslation U S e he x (embed U S e he u) -
        scaledTranslation U S e he y (embed U S e he u) := by
    rw [map_sub,← ContinuousLinearMap.mul_apply,← scaledTranslation_add,
      show y+(x-y) = x by abel]
  rw [← hh,scaledTranslation_isometry]
  exact hzero (x-y)

theorem scaledTranslation_strong (hp : ∀ n, 0 < e n)
    (v : Hilbert U S e he) :
    Continuous (fun x : FourMomentum => scaledTranslation U S e he x v) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨u,hu⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v
    (show 0 < ε/4 by positivity)
  obtain ⟨C,hC,h⟩ := scaledTranslation_lipschitz_embed U S e he hp u
  let δ := ε / (2*(C+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hd,fun y hy => ?_⟩
  have heq (a : FourMomentum) :
      dist (scaledTranslation U S e he a v)
        (scaledTranslation U S e he a (embed U S e he u)) =
      dist v (embed U S e he u) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,scaledTranslation_isometry]
  have hmid : dist (scaledTranslation U S e he y (embed U S e he u))
      (scaledTranslation U S e he x (embed U S e he u)) < ε/2 := by
    rw [dist_eq_norm] at hy ⊢
    refine (h y x).trans_lt ?_
    calc
      C*‖y-x‖ ≤ (C+1)*‖y-x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C+1)*δ := mul_lt_mul_of_pos_left hy (by positivity)
      _ = _ := by dsimp [δ]; field_simp; ring
  calc
    dist (scaledTranslation U S e he y v) (scaledTranslation U S e he x v)
      ≤ dist (scaledTranslation U S e he y v)
          (scaledTranslation U S e he y (embed U S e he u)) +
        dist (scaledTranslation U S e he y (embed U S e he u))
          (scaledTranslation U S e he x v) := dist_triangle _ _ _
    _ ≤ dist (scaledTranslation U S e he y v)
          (scaledTranslation U S e he y (embed U S e he u)) +
        (dist (scaledTranslation U S e he y (embed U S e he u))
          (scaledTranslation U S e he x (embed U S e he u)) +
          dist (scaledTranslation U S e he x (embed U S e he u))
            (scaledTranslation U S e he x v)) :=
        add_le_add_left (dist_triangle _ _ _) _
    _ < ε := by
      rw [heq,dist_comm (scaledTranslation U S e he x (embed U S e he u)),heq]
      change dist v (embed U S e he u) < ε/4 at hu
      linarith


#print axioms XuGap.actual_timePhase_sub_one
#print axioms XuGap.actual_phase_bound
#print axioms XuGap.JointSpectrum.actual_scaled_U_change
#print axioms XuGap.ActualUltraPreHilbert.embed_norm_le_of_pointwise
#print axioms XuGap.ActualUltraPreHilbert.scaledTranslation_lipschitz_embed
#print axioms XuGap.ActualUltraPreHilbert.scaledTranslation_strong
end ActualUltraPreHilbert
end XuGap
