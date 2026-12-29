import XuGap.OriginalU10FreeParticleSpectrum851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (Ω:H) (hΩ:‖Ω‖=1)
 (ν:Measure Spatial) [SigmaFinite ν] [NoAtoms ν]
 (density: H→(n:ℕ)→(Fin (n+1)→Spatial)→ℝ≥0∞)
 (hSpectrum:∀ v:H,S.μ v=(ENNReal.ofReal (‖⟪Ω,v⟫_ℂ‖^2)) • Measure.dirac (0:FourMomentum)+
      Measure.sum (fun n=>originalU10FreeParticleMeasure851 ν n (density v n)))
include hSpectrum in
/-- Literal free Fock spectral measure has its zero-energy mass only in
the vacuum summand. The positive-particle density is the actual Fock
wavefunction squared (including polarizations), with the same S. -/
theorem originalU10FreeZeroMass851 (v:H):
    S.μ v originalU10FreeZeroSet851=ENNReal.ofReal (‖⟪Ω,v⟫_ℂ‖^2):=by
  rw [hSpectrum,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply' _ originalU10FreeZeroSet_measurable851,
    Measure.sum_apply _ originalU10FreeZeroSet_measurable851]
  have hz:(0:FourMomentum)∈originalU10FreeZeroSet851:=by
    simp [originalU10FreeZeroSet851]
  simp only [Set.indicator_of_mem hz,smul_eq_mul,mul_one,
    originalU10FreeParticleMeasure_zero851,tsum_zero,add_zero,Pi.one_apply]

theorem originalU10FreeCutSquare851 (v:H):
    ‖S.cut 0 v‖^2=(S.μ v originalU10FreeZeroSet851).toReal:=by
  letI:=S.finite v
  unfold JointSpectrum.cut
  rw [S.square (energySymbol_bounded 0)]
  have h:(fun p=>‖energySymbol 0 p‖^2)=originalU10FreeZeroSet851.indicator (fun _=> (1:ℝ)):=by
    funext p
    by_cases hp:p.1≤0 <;> simp [energySymbol,originalU10FreeZeroSet851,hp]
  rw [h,integral_indicator originalU10FreeZeroSet_measurable851,integral_const]
  simp
  rfl
include hSpectrum in
theorem originalU10FreeCutNorm851 (v:H):
    ‖S.cut 0 v‖^2=‖⟪Ω,v⟫_ℂ‖^2:=by
  rw [originalU10FreeCutSquare851 S,originalU10FreeZeroMass851 S Ω ν density hSpectrum,
    ENNReal.toReal_ofReal (sq_nonneg _)]
include hΩ hSpectrum in
theorem originalU10FreeVacuumFixed851:S.cut 0 Ω=Ω:=by
  let C:=S.cut 0
  have hn:‖C Ω‖^2=1:=by
    dsimp [C]
    rw [originalU10FreeCutNorm851 S Ω ν density hSpectrum,inner_self_eq_norm_sq_to_K]
    simp [hΩ]
  have he:⟪C Ω,Ω⟫_ℂ=⟪C Ω,C Ω⟫_ℂ:=by
    have h:⟪C (C Ω),Ω⟫_ℂ=⟪C Ω,C Ω⟫_ℂ:=(S.cut_band 0).hermitian (C Ω) Ω
    rw [(S.cut_band 0).idem] at h
    exact h
  have hzero:‖C Ω-Ω‖^2=0:=by
    rw [norm_sub_sq (𝕜:=ℂ),he,←norm_sq_eq_re_inner,hn,hΩ]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hzero))
include hΩ hSpectrum in
/-- The free vacuum projection is exactly rank one, even on the
physical invariant subspace: no other zero-energy vector is admitted. -/
theorem originalU10FreeFockRankOne851 (v:H):S.cut 0 v=⟪Ω,v⟫_ℂ•Ω:=by
  let c:=⟪Ω,v⟫_ℂ
  have hi:⟪Ω,v-c•Ω⟫_ℂ=0:=by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [hΩ,c]
  have hn:‖S.cut 0 (v-c•Ω)‖^2=0:=by
    rw [originalU10FreeCutNorm851 S Ω ν density hSpectrum,hi]
    simp
  have he:=norm_eq_zero.mp (pow_eq_zero hn)
  rw [map_sub,map_smul,originalU10FreeVacuumFixed851 S Ω hΩ ν density hSpectrum] at he
  exact sub_eq_zero.mp he
#print axioms originalU10FreeZeroMass851
#print axioms originalU10FreeCutSquare851
#print axioms originalU10FreeCutNorm851
#print axioms originalU10FreeVacuumFixed851
#print axioms originalU10FreeFockRankOne851
end
end XuGap.NativeSchwartz
