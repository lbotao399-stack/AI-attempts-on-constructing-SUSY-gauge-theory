import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
    (B D : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)

theorem nativeLimitBlock_formal (h : ∀ l m i x y,
    ⟪B.data l m i x,y⟫_ℂ = ⟪x,D.data m l i y⟫_ℂ)
    (l m : ℕ) (x y : Hilbert U S e he) :
    ⟪nativeLimitBlock U S e he B l m x,y⟫_ℂ =
      ⟪x,nativeLimitBlock U S e he D m l y⟫_ℂ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((nativeLimitBlock U S e he B l m).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  | ih x =>
    induction y using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (nativeLimitBlock U S e he D m l).continuous)
    | ih y =>
      change ⟪nativeLimitBlock U S e he B l m (embed U S e he x),embed U S e he y⟫_ℂ =
        ⟪embed U S e he x,nativeLimitBlock U S e he D m l (embed U S e he y)⟫_ℂ
      unfold nativeLimitBlock
      rw [mapHilbert_embed,mapHilbert_embed,embed_inner,embed_inner]
      unfold ActualBandSeq.limitInner
      congr 1
      funext i
      exact h l m i _ _

theorem nativeRapid_formal_finite (h : ∀ l m i x y,
    ⟪B.data l m i x,y⟫_ℂ = ⟪x,D.data m l i y⟫_ℂ)
    (l m : ℕ) (x y : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he m (Nat.cast_nonneg m) x = (x:Hilbert U S e he))
    (hy : scaledCut U S e he l (Nat.cast_nonneg l) y = (y:Hilbert U S e he)) :
    ⟪(nativeActualRapidMapFromWindows U S e he B hp p hB).value
        (actualJointSpectrum U S e he hp).resolution x,(y:Hilbert U S e he)⟫_ℂ =
      ⟪(x:Hilbert U S e he),(nativeActualRapidMapFromWindows U S e he D hp q hD).value
        (actualJointSpectrum U S e he hp).resolution y⟫_ℂ := by
  rw [nativeActualRapidMap_aux_agreement U S e he B hp p hB m x hx,
    nativeActualRapidMap_aux_agreement U S e he D hp q hD l y hy]
  conv_lhs => rw [← hy,← scaledCut_hermitian U S e he l (Nat.cast_nonneg l),
    ← ContinuousLinearMap.mul_apply,nativeActualLimitBlocks_left]
  conv_rhs => rw [← hx,scaledCut_hermitian U S e he m (Nat.cast_nonneg m),
    ← ContinuousLinearMap.mul_apply,nativeActualLimitBlocks_left]
  exact nativeLimitBlock_formal U S e he B D h l m x y

theorem nativeRapid_formal (h : ∀ l m i x y,
    ⟪B.data l m i x,y⟫_ℂ = ⟪x,D.data m l i y⟫_ℂ)
    (x y : (actualJointSpectrum U S e he hp).resolution.smooth) :
    ⟪(nativeActualRapidMapFromWindows U S e he B hp p hB).value
        (actualJointSpectrum U S e he hp).resolution x,(y:Hilbert U S e he)⟫_ℂ =
      ⟪(x:Hilbert U S e he),(nativeActualRapidMapFromWindows U S e he D hp q hD).value
        (actualJointSpectrum U S e he hp).resolution y⟫_ℂ := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he D hp q hD
  let u (n : ℕ) := actualEnergyPlateauSmooth T n x
  let v (n : ℕ) := actualEnergyPlateauSmooth T n y
  have hP (z : T.resolution.smooth) : Tendsto (fun n : ℕ => (actualEnergyPlateauSmooth T n z:Hilbert U S e he)) atTop (𝓝 (z:Hilbert U S e he)) := by
    change Tendsto (fun n : ℕ => T.read (upperEnergyRamp n 0) z) atTop (𝓝 (z:Hilbert U S e he))
    have h1 : BoundedSymbol (fun _ : FourMomentum => (1:ℂ)) := ⟨measurable_const,1,fun _ => norm_one.le⟩
    have hh := T.strong (F:=atTop) (fun n : ℕ => upperEnergyRamp n 0) (fun _ => (1:ℂ))
      (fun n => upperEnergyRamp_bounded n 0) h1
      (K:=2) (fun n p => (norm_sub_le _ _).trans (by linarith [upperEnergyRamp_bounds n 0 p,norm_one (α:=ℂ)]))
      (fun p => by
        obtain ⟨n,hn⟩ := exists_nat_ge p.1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n] with m hm
        exact (upperEnergyRamp_one m 0 p (hn.trans (by exact_mod_cast hm))).symm) z
    simpa only [T.one,ContinuousLinearMap.one_apply] using hh
  have hx : Tendsto (fun n => (u n:Hilbert U S e he)) atTop (𝓝 (x:Hilbert U S e he)) := by
    exact hP x
  have hy : Tendsto (fun n => (v n:Hilbert U S e he)) atTop (𝓝 (y:Hilbert U S e he)) := by
    exact hP y
  have hF : Tendsto (fun n => F.value T.resolution (u n)) atTop (𝓝 (F.value T.resolution x)) := by
    obtain ⟨C,hC,h⟩ := actualRapidBandMap_plateau_error T F x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa [one_div,div_eq_mul_inv,add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact h n) ht
  have hG : Tendsto (fun n => G.value T.resolution (v n)) atTop (𝓝 (G.value T.resolution y)) := by
    obtain ⟨C,hC,h⟩ := actualRapidBandMap_plateau_error T G y
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa [one_div,div_eq_mul_inv,add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact h n) ht
  apply tendsto_nhds_unique ((hF.inner hy).congr' ?_) (hx.inner hG)
  apply Eventually.of_forall
  intro n
  have hu : scaledCut U S e he (n+2:ℕ) (Nat.cast_nonneg _) (u n) = (u n:Hilbert U S e he) :=
    DFunLike.congr_fun (nativePlateau_aux_upper U S e he hp n) (x:Hilbert U S e he)
  have hv : scaledCut U S e he (n+2:ℕ) (Nat.cast_nonneg _) (v n) = (v n:Hilbert U S e he) :=
    DFunLike.congr_fun (nativePlateau_aux_upper U S e he hp n) (y:Hilbert U S e he)
  exact nativeRapid_formal_finite U S e he hp B D p q hB hD h (n+2) (n+2) (u n) (v n) hu hv

#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_formal
#print axioms XuGap.ActualUltraPreHilbert.nativeRapid_formal_finite
#print axioms XuGap.ActualUltraPreHilbert.nativeRapid_formal
end ActualUltraPreHilbert
end XuGap
