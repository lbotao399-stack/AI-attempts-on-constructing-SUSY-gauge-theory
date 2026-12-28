import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
import XuGap.ActualFiniteBandUltralimitNativeMoment
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)

theorem scaledCut_translation_commute (m : ℕ) (z : FourMomentum) :
    Commute (scaledCut U S e he m (Nat.cast_nonneg m)) (scaledTranslation U S e he z) := by
  apply hilbert_ext_embed
  intro u
  unfold scaledCut scaledTranslation
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (S.U_cut ((e i)⁻¹ • z) (e i*m)).eq.symm (u.seq.val i)

variable (B B' : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hB' : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B' j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)
    (z : FourMomentum)
    (h : ∀ l m i, B'.data l m i * S.U ((e i)⁻¹ • z) =
      S.U ((e i)⁻¹ • z)*B.data l m i)

include h in
theorem nativeLimitBlock_translation (l m : ℕ) :
    nativeLimitBlock U S e he B' l m * scaledTranslation U S e he z =
      scaledTranslation U S e he z * nativeLimitBlock U S e he B l m := by
  apply hilbert_ext_embed
  intro u
  unfold nativeLimitBlock scaledTranslation
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (h l m i) (u.seq.val i)

def nativeTranslatedCore (x : (actualJointSpectrum U S e he hp).resolution.smooth) :
    (actualJointSpectrum U S e he hp).resolution.smooth :=
  ⟨(actualJointSpectrum U S e he hp).U z x,
    (actualJointSpectrum U S e he hp).U_smooth z x.property⟩

include h in
theorem nativeRapid_translation_finite (m : ℕ)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he m (Nat.cast_nonneg m) x = (x:Hilbert U S e he)) :
    (nativeActualRapidMapFromWindows U S e he B' hp q hB').value
      (actualJointSpectrum U S e he hp).resolution (nativeTranslatedCore U S e he hp z x) =
      (actualJointSpectrum U S e he hp).U z
        ((nativeActualRapidMapFromWindows U S e he B hp p hB).value
          (actualJointSpectrum U S e he hp).resolution x) := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he B' hp q hB'
  let V := scaledTranslation U S e he z
  let y := nativeTranslatedCore U S e he hp z x
  have hy0 : (y:Hilbert U S e he)=V x := by
    change T.U z x = _
    rw [actualJointSpectrum_translation]
  have hy : scaledCut U S e he m (Nat.cast_nonneg m) y = (y:Hilbert U S e he) := by
    rw [hy0,← ContinuousLinearMap.mul_apply,(scaledCut_translation_commute U S e he m z).eq,
      ContinuousLinearMap.mul_apply,hx]
  have hproj (l : ℕ) : scaledCut U S e he l (Nat.cast_nonneg l) (G.value T.resolution y) =
      scaledCut U S e he l (Nat.cast_nonneg l) (V (F.value T.resolution x)) := by
    rw [nativeActualRapidMap_aux_agreement U S e he B' hp q hB' m y hy,
      nativeActualRapidMap_aux_agreement U S e he B hp p hB m x hx,
      ← ContinuousLinearMap.mul_apply,nativeActualLimitBlocks_left U S e he B',
      hy0,← ContinuousLinearMap.mul_apply,nativeLimitBlock_translation U S e he B B' z h l m]
    change (V*nativeLimitBlock U S e he B l m) x =
      scaledCut U S e he l (Nat.cast_nonneg l) (V ((nativeActualLimitBlocks U S e he B).out m x))
    have hc := DFunLike.congr_fun (scaledCut_translation_commute U S e he l z).eq
      ((nativeActualLimitBlocks U S e he B).out m x)
    change scaledCut U S e he l (Nat.cast_nonneg l) (V ((nativeActualLimitBlocks U S e he B).out m x)) =
      V (scaledCut U S e he l (Nat.cast_nonneg l) ((nativeActualLimitBlocks U S e he B).out m x)) at hc
    rw [hc,← ContinuousLinearMap.mul_apply (scaledCut U S e he l (Nat.cast_nonneg l)),
      nativeActualLimitBlocks_left U S e he B,ContinuousLinearMap.mul_apply]
  have heq := tendsto_nhds_unique ((scaledCut_exhaust U S e he (G.value T.resolution y)).congr'
    (Eventually.of_forall hproj)) (scaledCut_exhaust U S e he (V (F.value T.resolution x)))
  change G.value T.resolution y = T.U z (F.value T.resolution x)
  rw [actualJointSpectrum_translation]
  exact heq

include h in
theorem nativeRapid_translation (x : (actualJointSpectrum U S e he hp).resolution.smooth) :
    (nativeActualRapidMapFromWindows U S e he B' hp q hB').value
      (actualJointSpectrum U S e he hp).resolution (nativeTranslatedCore U S e he hp z x) =
      (actualJointSpectrum U S e he hp).U z
        ((nativeActualRapidMapFromWindows U S e he B hp p hB).value
          (actualJointSpectrum U S e he hp).resolution x) := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he B' hp q hB'
  let y := nativeTranslatedCore U S e he hp z x
  have hc (n : ℕ) : nativeTranslatedCore U S e he hp z (actualEnergyPlateauSmooth T n x) =
      actualEnergyPlateauSmooth T n y := by
    apply Subtype.ext
    change T.U z (actualEnergyPlateau T n x) = actualEnergyPlateau T n (T.U z x)
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
    change (T.read (translationWave z)*T.read (upperEnergyRamp n 0)) x =
      (T.read (upperEnergyRamp n 0)*T.read (translationWave z)) x
    rw [← T.mul (translationWave_bounded _) (upperEnergyRamp_bounded _ _),
      ← T.mul (upperEnergyRamp_bounded _ _) (translationWave_bounded _)]
    exact congrArg (fun f => T.read f x) (funext fun _ => mul_comm _ _)
  have hLim (A : ActualRapidBandMap T.resolution) (v : T.resolution.smooth) :
      Tendsto (fun n : ℕ => A.value T.resolution (actualEnergyPlateauSmooth T n v))
        atTop (𝓝 (A.value T.resolution v)) := by
    obtain ⟨C,hC,herr⟩ := actualRapidBandMap_plateau_error T A v
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa [one_div,div_eq_mul_inv,add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact herr n) ht
  have hG := hLim G y
  have hF := ((T.U z).continuous.continuousAt.tendsto.comp (hLim F x))
  apply tendsto_nhds_unique (hG.congr' ?_) hF
  apply Eventually.of_forall
  intro n
  change G.value T.resolution (actualEnergyPlateauSmooth T n y) = T.U z (F.value T.resolution (actualEnergyPlateauSmooth T n x))
  rw [← hc]
  have hx : scaledCut U S e he (n+2:ℕ) (Nat.cast_nonneg _) (actualEnergyPlateauSmooth T n x) =
      (actualEnergyPlateauSmooth T n x:Hilbert U S e he) :=
    DFunLike.congr_fun (nativePlateau_aux_upper U S e he hp n) (x:Hilbert U S e he)
  exact nativeRapid_translation_finite U S e he hp B B' p q hB hB' z h (n+2) _ hx

#print axioms XuGap.ActualUltraPreHilbert.scaledCut_translation_commute
#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_translation
#print axioms XuGap.ActualUltraPreHilbert.nativeRapid_translation_finite
#print axioms XuGap.ActualUltraPreHilbert.nativeRapid_translation
end ActualUltraPreHilbert
end XuGap
