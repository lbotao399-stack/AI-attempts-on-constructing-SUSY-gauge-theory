import XuGap.ActualCommonRNGaussianIntegrated
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)

theorem actualGaussianWavePair_integrable (n:ℕ) (u v:H):
    Integrable (fun t:ℝ=>actualGaussianTimeWeight n t*⟪u,S.U (t,0) v⟫_ℂ):=by
  apply ((actualGaussianTimeWeight_integrable n).norm.mul_const (‖u‖*‖v‖)).mono'
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · unfold actualGaussianTimeWeight
      fun_prop
    · exact continuous_const.inner ((S.U_strong v).comp (by fun_prop))
  · apply Eventually.of_forall
    intro t
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((S.U (t,0)).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.cost (translationWave_bounded _) 1 (fun p=>by rw [translationWave_norm])))

/-- Exact integrated Gaussian time wave equals the actual bounded
spectral read on every mixed matrix coefficient, by arbitrary-operator
polarization. This is the original representation, not another H. -/
theorem actualGaussianIntegratedMixed (n:ℕ) (u v:H):
    (∫ t:ℝ,actualGaussianTimeWeight n t*⟪u,S.U (t,0) v⟫_ℂ)=
      ⟪u,S.read (actualEnergyGaussian n) v⟫_ℂ:=by
  let a:=fun t:ℝ=>actualGaussianTimeWeight n t * ⟪u+v,S.U (t,0) (u+v)⟫_ℂ
  let b:=fun t:ℝ=>actualGaussianTimeWeight n t * ⟪u-v,S.U (t,0) (u-v)⟫_ℂ
  let c:=fun t:ℝ=>actualGaussianTimeWeight n t * ⟪u+Complex.I•v,S.U (t,0) (u+Complex.I•v)⟫_ℂ
  let d:=fun t:ℝ=>actualGaussianTimeWeight n t * ⟪u-Complex.I•v,S.U (t,0) (u-Complex.I•v)⟫_ℂ
  have he:(fun t:ℝ=>4*(actualGaussianTimeWeight n t*⟪u,S.U (t,0) v⟫_ℂ))=
      fun t=>a t-b t-Complex.I*(c t-d t):=by
    funext t
    have hp:=actualSectors_polarize (S.U (t,0)) u v
    dsimp [a,b,c,d]
    linear_combination actualGaussianTimeWeight n t*hp
  have hh:=congrArg (fun f:ℝ→ℂ=>∫ t,f t) he
  change (∫ t:ℝ,(4:ℂ)*(actualGaussianTimeWeight n t*⟪u,S.U (t,0) v⟫_ℂ))=
      ∫ t:ℝ,a t-b t-Complex.I*(c t-d t) at hh
  have ha:Integrable a:=actualGaussianWavePair_integrable S n _ _
  have hb:Integrable b:=actualGaussianWavePair_integrable S n _ _
  have hc:Integrable c:=actualGaussianWavePair_integrable S n _ _
  have hd:Integrable d:=actualGaussianWavePair_integrable S n _ _
  have hab:Integrable (fun t=>a t-b t):=ha.sub hb
  have hcd:Integrable (fun t=>c t-d t):=hc.sub hd
  have hIcd:Integrable (fun t=>Complex.I*(c t-d t)):=hcd.const_mul _
  rw [integral_const_mul,integral_sub hab hIcd,integral_sub ha hb,integral_const_mul,integral_sub hc hd] at hh
  dsimp [a,b,c,d] at hh
  simp only [actualGaussianIntegratedDiagonal] at hh
  have hp:=actualSectors_polarize (S.read (actualEnergyGaussian n)) u v
  linear_combination (hh-hp)/4

#print axioms XuGap.actualGaussianWavePair_integrable
#print axioms XuGap.actualGaussianIntegratedMixed
end XuGap
