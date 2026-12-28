import XuGap.ActualFiniteBandUltralimitNativeCoreAgreement
import XuGap.ActualSpectralPlateauField
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
section NativePlateauProduct
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n)

theorem nativePlateau_aux_upper (n : ℕ) :
    scaledCut U S e he ((n+2:ℕ):ℝ) (Nat.cast_nonneg _) *
      actualEnergyPlateau (actualJointSpectrum U S e he hp) n =
        actualEnergyPlateau (actualJointSpectrum U S e he hp) n := by
  let T := actualJointSpectrum U S e he hp
  have h := actualAuxCut_right_sandwich U S e he T
    (actualJointSpectrum_continuous U S e he hp) ((n:ℝ)+1) 1 (by positivity) (by norm_num) hp
  have h' : scaledCut U S e he ((n+2:ℕ):ℝ) (Nat.cast_nonneg _) * T.cut ((n:ℝ)+1) =
      T.cut ((n:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,show ((n:ℝ)+1)+1=(n:ℝ)+2 by ring] using h
  change scaledCut U S e he ((n+2:ℕ):ℝ) (Nat.cast_nonneg _) * actualEnergyPlateau T n = _
  rw [← actualEnergyPlateau_cut T n,← mul_assoc,h']

theorem nativePlateau_aux_right (n : ℕ) :
    actualEnergyPlateau (actualJointSpectrum U S e he hp) n *
      scaledCut U S e he ((n+2:ℕ):ℝ) (Nat.cast_nonneg _) =
        actualEnergyPlateau (actualJointSpectrum U S e he hp) n := by
  let T := actualJointSpectrum U S e he hp
  have hsym (x y : Hilbert U S e he) : ⟪actualEnergyPlateau T n x,y⟫_ℂ =
      ⟪x,actualEnergyPlateau T n y⟫_ℂ := by
    unfold actualEnergyPlateau
    have hs : (fun p => star (upperEnergyRamp n 0 p)) = upperEnergyRamp n 0 := by
      funext p
      unfold upperEnergyRamp
      exact Complex.conj_ofReal _
    rw [T.starLaw (upperEnergyRamp_bounded n 0),hs]
  exact hermitian_product_reverse U S e he _ _ _ (scaledCut_hermitian U S e he _ _)
    hsym hsym (nativePlateau_aux_upper U S e he hp n)

theorem nativePlateau_component (n : ℕ) :
    actualEnergyPlateau (actualJointSpectrum U S e he hp) n =
      auxRead U S e he (upperEnergyRamp n 0) (upperEnergyRamp_bounded n 0) 1
        (upperEnergyRamp_bounds n 0) := by
  unfold actualEnergyPlateau
  rw [actualJointSpectrum_continuous U S e he hp _ _ (upperEnergyRamp_continuous _ _)]
  exact readBounded_eq U S e he _ _ 1 (upperEnergyRamp_bounds n 0)

variable (B D : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)

theorem nativePlateau_ordered_product (l n m : ℕ)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he m (Nat.cast_nonneg m) x = (x:Hilbert U S e he)) :
    scaledCut U S e he l (Nat.cast_nonneg l)
      ((nativeActualRapidMapFromWindows U S e he B hp p hB).value
        (actualJointSpectrum U S e he hp).resolution
        (actualEnergyPlateauSmooth (actualJointSpectrum U S e he hp) n
          ((nativeActualRapidMapFromWindows U S e he D hp q hD).linear
            (actualJointSpectrum U S e he hp).resolution x))) =
    nativeLimitBlock U S e he B l (n+2)
      (actualEnergyPlateau (actualJointSpectrum U S e he hp) n
        (nativeLimitBlock U S e he D (n+2) m x)) := by
  let T := actualJointSpectrum U S e he hp
  let F := nativeActualRapidMapFromWindows U S e he B hp p hB
  let G := nativeActualRapidMapFromWindows U S e he D hp q hD
  let y := G.linear T.resolution x
  let z := actualEnergyPlateauSmooth T n y
  have hz : scaledCut U S e he ((n+2:ℕ):ℝ) (Nat.cast_nonneg _) z = (z:Hilbert U S e he) :=
    DFunLike.congr_fun (nativePlateau_aux_upper U S e he hp n) (y:Hilbert U S e he)
  change scaledCut U S e he l (Nat.cast_nonneg l) (F.value T.resolution z) = _
  rw [nativeActualRapidMap_aux_agreement U S e he B hp p hB (n+2) z hz,
    ← ContinuousLinearMap.mul_apply,nativeActualLimitBlocks_left U S e he B]
  congr 1
  change actualEnergyPlateau T n (G.value T.resolution x) =
    actualEnergyPlateau T n (nativeLimitBlock U S e he D (n+2) m x)
  rw [nativeActualRapidMap_aux_agreement U S e he D hp q hD m x hx,
    ← nativeActualLimitBlocks_left U S e he D,ContinuousLinearMap.mul_apply]
  exact (DFunLike.congr_fun (nativePlateau_aux_right U S e he hp n)
    ((nativeActualLimitBlocks U S e he D).out m x)).symm

#print axioms XuGap.ActualUltraPreHilbert.nativePlateau_aux_upper
#print axioms XuGap.ActualUltraPreHilbert.nativePlateau_aux_right
#print axioms XuGap.ActualUltraPreHilbert.nativePlateau_component
#print axioms XuGap.ActualUltraPreHilbert.nativePlateau_ordered_product
end ActualUltraPreHilbert
end NativePlateauProduct
end XuGap
