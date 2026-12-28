import XuGap.ActualFiniteBandUltralimitNativeProductLimit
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

theorem nativeFullProductAgreement (R : NativeBoundedMap S e) (l m : ℕ)
    (hTail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n i,
      ‖(nativePlateauProductBlock S e B D l n m).data i-R.data i‖ ≤ C/(1+(n:ℝ)))
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he m (Nat.cast_nonneg m) x = (x:Hilbert U S e he)) :
    scaledCut U S e he l (Nat.cast_nonneg l)
      ((nativeActualRapidMapFromWindows U S e he B hp p hB).value
        (actualJointSpectrum U S e he hp).resolution
        ((nativeActualRapidMapFromWindows U S e he D hp q hD).linear
          (actualJointSpectrum U S e he hp).resolution x)) =
      R.limit U S e he x := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he D hp q hD
  let y := G.linear T.resolution x
  let P := scaledCut U S e he l (Nat.cast_nonneg l)
  let A (n : ℕ) := F.value T.resolution (actualEnergyPlateauSmooth T n y)
  let a := F.value T.resolution y
  have hA : Tendsto A atTop (𝓝 a) := by
    obtain ⟨C,hC,h⟩ := actualRapidBandMap_plateau_error T F y
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact h n) ht
  obtain ⟨C,hC,hTail⟩ := hTail
  have hn (n : ℕ) : ‖P (A n)-R.limit U S e he x‖ ≤ (C/(1+(n:ℝ)))*‖(x:Hilbert U S e he)‖ := by
    let Q := nativePlateauProductBlock S e B D l n m
    let E := NativeBoundedMap.diff S e he Q R (C/(1+(n:ℝ))) (hTail n)
    have hnormBound : ‖Q.limit U S e he-R.limit U S e he‖ ≤ C/(1+(n:ℝ)) := by
      rw [NativeBoundedMap.diff_exact U S e he Q R E (fun _=>rfl)]
      exact NativeBoundedMap.limit_cost U S e he E
    have hnorm := (Q.limit U S e he - R.limit U S e he).le_of_opNorm_le
      hnormBound (x:Hilbert U S e he)
    unfold Q at hnorm
    rw [nativePlateauProductBlock_limit U S e he hp,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← nativePlateau_ordered_product U S e he hp B D p q hB hD l n m x hx] at hnorm
    exact hnorm
  have ht : Tendsto (fun n : ℕ => (C/(1+(n:ℝ)))*‖(x:Hilbert U S e he)‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ => C/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    simpa using hc.mul_const ‖(x:Hilbert U S e he)‖
  have ha := (P.continuous.continuousAt.tendsto.comp hA).sub
    (tendsto_const_nhds (x:=R.limit U S e he x))
  have h0 := le_of_tendsto_of_tendsto ha.norm ht (Eventually.of_forall hn)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

#print axioms XuGap.ActualUltraPreHilbert.nativeFullProductAgreement
end ActualUltraPreHilbert
end XuGap
