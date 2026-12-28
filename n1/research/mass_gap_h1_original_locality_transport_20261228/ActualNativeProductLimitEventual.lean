import XuGap.ActualFiniteBandUltralimitNativeProductBlock
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n)
    (B D : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)

theorem nativePlateau_product_limit_eventual (z : ℂ)
    (hTail : ∀ l m : ℕ, ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n, N≤n → ∀ i,
      ‖(nativePlateauProductBlock S e B D l n m).data i -
        z • (nativePlateauProductBlock S e D B l n m).data i‖ ≤ ε)
    (m : ℕ) (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he m (Nat.cast_nonneg m) x = (x:Hilbert U S e he)) :
    (nativeActualRapidMapFromWindows U S e he B hp p hB).value
      (actualJointSpectrum U S e he hp).resolution
      ((nativeActualRapidMapFromWindows U S e he D hp q hD).linear
        (actualJointSpectrum U S e he hp).resolution x) =
    z • (nativeActualRapidMapFromWindows U S e he D hp q hD).value
      (actualJointSpectrum U S e he hp).resolution
      ((nativeActualRapidMapFromWindows U S e he B hp p hB).linear
        (actualJointSpectrum U S e he hp).resolution x) := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he D hp q hD
  let y := G.linear T.resolution x
  let w := F.linear T.resolution x
  let a := F.value T.resolution y
  let b := z • G.value T.resolution w
  have hproj (l : ℕ) : scaledCut U S e he l (Nat.cast_nonneg l) a =
      scaledCut U S e he l (Nat.cast_nonneg l) b := by
    let P := scaledCut U S e he l (Nat.cast_nonneg l)
    let A (n : ℕ) := F.value T.resolution (actualEnergyPlateauSmooth T n y)
    let Z (n : ℕ) := z • G.value T.resolution (actualEnergyPlateauSmooth T n w)
    have hA : Tendsto A atTop (𝓝 a) := by
      obtain ⟨C,hC,h⟩ := actualRapidBandMap_plateau_error T F y
      apply tendsto_iff_norm_sub_tendsto_zero.2
      have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
        simpa [one_div,div_eq_mul_inv,add_comm] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact h n) ht
    have hZ : Tendsto Z atTop (𝓝 b) := by
      apply Tendsto.const_smul
      obtain ⟨C,hC,h⟩ := actualRapidBandMap_plateau_error T G w
      apply tendsto_iff_norm_sub_tendsto_zero.2
      have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
        simpa [one_div,div_eq_mul_inv,add_comm] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact h n) ht
    have hn (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop, ‖P (A n)-P (Z n)‖ ≤ ε*‖(x:Hilbert U S e he)‖ := by
      obtain ⟨N,hN⟩ := hTail l m ε hε
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnorm := ((nativePlateauProductBlock S e B D l n m).limit U S e he -
        z • (nativePlateauProductBlock S e D B l n m).limit U S e he).le_of_opNorm_le
          (nativePlateauProductBlock_compare U S e he B D l n m z _ (hN n hn)) (x:Hilbert U S e he)
      rw [nativePlateauProductBlock_limit U S e he hp,nativePlateauProductBlock_limit U S e he hp,
        ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        ← nativePlateau_ordered_product U S e he hp B D p q hB hD l n m x hx,
        ← nativePlateau_ordered_product U S e he hp D B q p hD hB l n m x hx] at hnorm
      unfold P Z
      rw [map_smul]
      exact hnorm
    have ha := (P.continuous.continuousAt.tendsto.comp hA).sub (P.continuous.continuousAt.tendsto.comp hZ)
    have h0 : ‖P a-P b‖≤0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have hδ : 0<ε/(1+‖(x:Hilbert U S e he)‖) := by positivity
      have he := le_of_tendsto ha.norm (hn _ hδ)
      refine he.trans ?_
      rw [zero_add,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  exact tendsto_nhds_unique ((scaledCut_exhaust U S e he a).congr' (Eventually.of_forall hproj))
    (scaledCut_exhaust U S e he b)

#print axioms XuGap.ActualUltraPreHilbert.nativePlateau_product_limit_eventual
end ActualUltraPreHilbert
end XuGap
