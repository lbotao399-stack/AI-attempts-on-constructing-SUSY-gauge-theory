import XuGap.ActualStationaryCoverFlattenSign948
import XuGap.ActualStationaryCoverNativeTaylor948
import XuGap.ActualStationaryDeckCharacterDefect948

/-! The same true common lifted binomial sign reads the actual
finite native weighted spectral sign in every unitary character.
All hypotheses are the original held gauge loops and loss. -/
noncomputable section
namespace XuGap.ActualStationaryCoverNativeSpectral948
open scoped BigOperators Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign XuGap.ActualMagneticSignMatrix
open XuGap.ActualStationaryNativeSignDefect948
open XuGap.ActualStationaryDeckCharacter948 XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualStationaryCoverProduct948 XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverPeriodization948 XuGap.ActualStationaryCoverGenericCharacter948
open XuGap.ActualStationaryCoverSignRead948 XuGap.ActualStationaryCoverSignSummable948
open XuGap.ActualStationaryCoverDefectRead948
open XuGap.ActualStationaryCoverNativeRead948 XuGap.ActualStationaryCoverNativeTaylor948
open XuGap.ActualStationaryUnperiodizedDefect948 XuGap.ActualStationaryCoverSignSource948
open XuGap.ActualStationaryCoverFlattenSign948
open XuGap.ActualStationaryWeightedGramProduct948
variable {n:ℕ} [NeZero n]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem native_cover_binomial_read (q:Fin 4→ℂ) (hq:∀i,‖q i‖=1)
    (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ) (h:loops A δ) (hsmall:loss δ<1):
    flatten (period (torusShift n) (actPhase (phase q) (nativeCoverTaylor k A)))=
      charSignSource q k A*(1+weightedSignTail (charSignSource q k A*charSignSource q k A-1)):=by
  have hq0:∀i,q i≠0:=fun i=>norm_ne_zero_iff.mp (by rw [hq];norm_num)
  have hc(j:ℕ):‖(signCoeff j:ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs];exact signCoeff_abs_le j
  let F:=coverSign k A
  let E:=coverDefect k A
  let C:=nativeMoment 0
  let ρ:=coverRho δ
  let B:=periodMat (torusShift n) (actPhase (phase q) F)
  have he(x:Site n)(r:Index):E x r=coverMul (torusShift n) F F x r-oneCover x r:=
    (actual_cover_square_defect k A x r).symm
  have hρ:0≤ρ:=coverRho_nonneg δ hδ
  have hρ1:ρ<1:=coverRho_lt δ hδ hsmall
  have hF:CoverBound coverWeight F C:=actual_coverSign_bound k A
  have hE:CoverBound coverWeight E ρ:=actual_cover_defect_row k A δ hδ h
  have hD:periodMat (torusShift n) (actPhase (phase q) E)=B^2-1:=
    phase_defect_read coverWeight coverWeight_ge coverWeight_zero coverWeight_mul
      (torusShift n) (torusShift_zero n) (torusShift_add n)
      (phase q) (phase_zero q) (phase_add q hq0) (phase_norm q hq) F E C
      (nativeMoment_nonneg 0) hF he
  have hS : ∀ x y : Site n, Summable (fun j : ℕ => (signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y) := by
    intro x y
    rw [←hD]
    exact finite_char_tail_summable coverWeight coverWeight_ge coverWeight_zero coverWeight_mul
      (torusShift n) (torusShift_zero n) (torusShift_add n)
      (phase q) (phase_zero q) (phase_add q hq0) (phase_norm q hq) E _ hc ρ hρ hρ1 hE x y
  have hr:=phase_sign_read coverWeight coverWeight_ge coverWeight_zero coverWeight_mul
      (torusShift n) (torusShift_zero n) (torusShift_add n)
      (phase q) (phase_zero q) (phase_add q hq0) (phase_norm q hq)
      F E C ρ (nativeMoment_nonneg 0) hρ hρ1 hF hE he _ hc
  change flatten (periodMat (torusShift n) (actPhase (phase q) (nativeCoverTaylor k A)))=_
  rw [show periodMat (torusShift n) (actPhase (phase q) (nativeCoverTaylor k A))=B*(1+Matrix.of (fun x y=>∑'j:ℕ,(signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y)) from hr]
  rw [flatten_sign_series B hS]
  rw [show flatten B=charSignSource q k A from actual_char_flatten q hq k A]

theorem native_cover_spectral_read (q:Fin 4→ℂ) (hq:∀i,‖q i‖=1)
    (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ) (h:loops A δ) (hsmall:loss δ<1):
    let hS:=char_hermitian q hq k A
    flatten (period (torusShift n) (actPhase (phase q) (nativeCoverTaylor k A)))=
      (hS.eigenvectorUnitary:Matrix (FullIndex n) (FullIndex n) ℂ) *
      Matrix.diagonal (fun j=>((hS.eigenvalues j/|hS.eigenvalues j|:ℝ):ℂ)) *
      star (hS.eigenvectorUnitary:Matrix (FullIndex n) (FullIndex n) ℂ):=by
  dsimp only
  rw [native_cover_binomial_read q hq k A δ hδ h hsmall]
  have hD:=char_weighted_defect q hq k A δ hδ h
  have hR:∀ i,∑ j,‖(charSignSource q k A*charSignSource q k A-1) i j‖≤loss δ:=by
    intro i
    calc
      _≤∑ j,fullWeight n i j*‖(charSignSource q k A*charSignSource q k A-1) i j‖:=by
        apply Finset.sum_le_sum
        intro j _
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1) (norm_nonneg _)
      _≤_:=hD.1 i
  have h0:0≤loss δ:=loss_nonneg hδ
  exact weighted_sign_eq_spectral _ (char_hermitian q hq k A) _ h0 hsmall hR

end XuGap.ActualStationaryCoverNativeSpectral948
end
#print axioms XuGap.ActualStationaryCoverNativeSpectral948.native_cover_binomial_read
#print axioms XuGap.ActualStationaryCoverNativeSpectral948.native_cover_spectral_read
