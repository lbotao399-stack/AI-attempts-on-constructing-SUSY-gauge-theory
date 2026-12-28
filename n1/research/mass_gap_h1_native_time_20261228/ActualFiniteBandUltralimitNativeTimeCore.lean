import XuGap.ActualFiniteBandUltralimitNativeMoment
import XuGap.ActualFiniteBandUltralimitNativeProductBlock
import XuGap.ActualRapidFieldCompositePlateau
import XuGap.GraphPower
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

theorem nativeTimeBlock_exact (l m : ℕ)
    (h : ∀ i, S.read (auxSymbol (actualPlateauMoment l) (e i)) * B.data l m i -
      B.data l m i * S.read (auxSymbol (actualPlateauMoment m) (e i)) = D.data l m i) :
    (actualJointSpectrum U S e he hp).read (actualPlateauMoment l) *
      nativeLimitBlock U S e he B l m -
      nativeLimitBlock U S e he B l m *
        (actualJointSpectrum U S e he hp).read (actualPlateauMoment m) =
        nativeLimitBlock U S e he D l m := by
  let A := nativeBoundedBlock S e B l m
  let R := nativeBoundedBlock S e D l m
  let X := nativeBoundedSymbol S e (actualPlateauMoment l) (actualPlateauMoment_bounded l) ((l:ℝ)+1)
    (actualPlateauMoment_bound l)
  let Y := nativeBoundedSymbol S e (actualPlateauMoment m) (actualPlateauMoment_bounded m) ((m:ℝ)+1)
    (actualPlateauMoment_bound m)
  let XA := NativeBoundedMap.product S e X A
  let AY := NativeBoundedMap.product S e A Y
  have h' : ∀ i, XA.data i - AY.data i = R.data i := h
  have hh := NativeBoundedMap.diff_exact U S e he XA AY R h'
  rw [← NativeBoundedMap.product_exact U S e he X A XA (fun _ => rfl),
    ← NativeBoundedMap.product_exact U S e he A Y AY (fun _ => rfl)] at hh
  unfold X Y A R at hh
  simp only [nativeBoundedBlock_limit,nativeBoundedSymbol_limit,
    ← nativeMoment_component U S e he hp l,← nativeMoment_component U S e he hp m] at hh
  exact hh

theorem nativeTimeCore_exact
    (h : ∀ l m i, S.read (auxSymbol (actualPlateauMoment l) (e i)) * B.data l m i -
      B.data l m i * S.read (auxSymbol (actualPlateauMoment m) (e i)) = D.data l m i)
    (m : ℕ) (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he m (Nat.cast_nonneg m) x = (x:Hilbert U S e he)) :
    (actualEnergyGenerator (actualJointSpectrum U S e he hp)
      ((nativeActualRapidMapFromWindows U S e he B hp p hB).linear
        (actualJointSpectrum U S e he hp).resolution x):Hilbert U S e he) -
    (nativeActualRapidMapFromWindows U S e he B hp p hB).value
      (actualJointSpectrum U S e he hp).resolution
      (actualEnergyGenerator (actualJointSpectrum U S e he hp) x) =
    (nativeActualRapidMapFromWindows U S e he D hp q hD).value
      (actualJointSpectrum U S e he hp).resolution x := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he D hp q hD
  let y := F.linear T.resolution x
  let v := actualEnergyGenerator T x
  have hv : (v:Hilbert U S e he) = T.read (actualPlateauMoment m) x := by
    rw [nativeMoment_component U S e he hp]
    exact nativeMoment_aux_agreement U S e he hp m x hx
  have hvfix : scaledCut U S e he m (Nat.cast_nonneg m) v = (v:Hilbert U S e he) := by
    rw [hv,← ContinuousLinearMap.mul_apply,← nativeMoment_commutes_aux U S e he hp m m,
      ContinuousLinearMap.mul_apply,hx]
  have hproj (l : ℕ) : scaledCut U S e he l (Nat.cast_nonneg l)
      ((actualEnergyGenerator T y : Hilbert U S e he)-F.value T.resolution v) =
        scaledCut U S e he l (Nat.cast_nonneg l) (G.value T.resolution x) := by
    rw [map_sub,nativeMoment_aux_projected U S e he hp l y]
    change T.read (actualPlateauMoment l)
      (scaledCut U S e he l (Nat.cast_nonneg l) (F.value T.resolution x))-
      scaledCut U S e he l (Nat.cast_nonneg l) (F.value T.resolution v) =
      scaledCut U S e he l (Nat.cast_nonneg l) (G.value T.resolution x)
    rw [nativeActualRapidMap_aux_agreement U S e he B hp p hB m x hx,
      nativeActualRapidMap_aux_agreement U S e he B hp p hB m v hvfix,
      nativeActualRapidMap_aux_agreement U S e he D hp q hD m x hx]
    have hL (u : Hilbert U S e he) : scaledCut U S e he l (Nat.cast_nonneg l)
        ((nativeActualLimitBlocks U S e he B).out m u) = nativeLimitBlock U S e he B l m u :=
      DFunLike.congr_fun (nativeActualLimitBlocks_left U S e he B l m) u
    have hR (u : Hilbert U S e he) : scaledCut U S e he l (Nat.cast_nonneg l)
        ((nativeActualLimitBlocks U S e he D).out m u) = nativeLimitBlock U S e he D l m u :=
      DFunLike.congr_fun (nativeActualLimitBlocks_left U S e he D l m) u
    simp only [hL,hR,hv]
    exact DFunLike.congr_fun (nativeTimeBlock_exact U S e he hp B D l m (h l m)) (x:Hilbert U S e he)
  exact tendsto_nhds_unique ((scaledCut_exhaust U S e he _).congr' (Eventually.of_forall hproj))
    (scaledCut_exhaust U S e he _)

#print axioms XuGap.ActualUltraPreHilbert.nativeTimeBlock_exact
#print axioms XuGap.ActualUltraPreHilbert.nativeTimeCore_exact
end ActualUltraPreHilbert
end XuGap
