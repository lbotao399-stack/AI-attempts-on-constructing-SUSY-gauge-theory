import XuGap.ActualNativeFullProductAgreement
import XuGap.ActualNativeOrbitIntegral
import XuGap.ActualNativePositiveProduct
import XuGap.ActualProbabilityTight
import XuGap.ActualSpectralPowerCore
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
    (m : ℕ) (u : ActualUltraPreHilbert U S e he)
    (hu : ∀ i, S.cut (e i*m) (u.seq.val i) = u.seq.val i)

omit [CompleteSpace H] in
include hu in
theorem nativeOrbit_aux_fixed (z : FourMomentum) :
    scaledCut U S e he m (Nat.cast_nonneg m)
      (scaledTranslation U S e he z (embed U S e he u)) =
      scaledTranslation U S e he z (embed U S e he u) := by
  unfold scaledTranslation
  rw [mapHilbert_embed]
  apply scaledCut_fixed_embed
  intro i
  change S.cut (e i*m) (S.U ((e i)⁻¹ • z) (u.seq.val i)) =
    S.U ((e i)⁻¹ • z) (u.seq.val i)
  rw [← ContinuousLinearMap.mul_apply,← (S.U_cut _ _).eq,ContinuousLinearMap.mul_apply,hu i]

def nativeOrbitSmooth (z : FourMomentum) :
    (actualJointSpectrum U S e he hp).resolution.smooth :=
  ⟨scaledTranslation U S e he z (embed U S e he u), by
    let T := actualJointSpectrum U S e he hp
    let x := scaledTranslation U S e he z (embed U S e he u)
    have h := nativeOrbit_aux_fixed U S e he m u hu z
    have hN := actualAuxCut_left_sandwich U S e he T
      (actualJointSpectrum_continuous U S e he hp) m (Nat.cast_nonneg m) hp
    have hv : T.cut m x = x := by
      calc
        _ = T.cut m (scaledCut U S e he m (Nat.cast_nonneg m) x) := by rw [h]
        _ = _ := (DFunLike.congr_fun hN x).trans h
    change x ∈ T.resolution.smooth
    rw [← hv]
    exact (actualEnergyCut T).domain m (Nat.cast_nonneg m) x⟩

variable (B D : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)
def nativeFieldAct : Module.End ℂ (actualJointSpectrum U S e he hp).resolution.smooth :=
  (nativeActualRapidMapFromWindows U S e he B hp p hB).linear
    (actualJointSpectrum U S e he hp).resolution

omit [CompleteSpace H] in
theorem actualNativeProductOrbit_eq (R : NativeBoundedMap S e)
    (hTail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n i,
      ‖(nativePlateauProductBlock S e B D m n m).data i-R.data i‖ ≤ C/(1+(n:ℝ)))
    (hAdj : ∀ x y : (actualJointSpectrum U S e he hp).resolution.smooth,
      ⟪(nativeFieldAct U S e he hp B p hB x:Hilbert U S e he),(y:Hilbert U S e he)⟫_ℂ =
      ⟪(x:Hilbert U S e he),(nativeFieldAct U S e he hp D q hD y:Hilbert U S e he)⟫_ℂ)
    (z : FourMomentum) :
    nativeActualOrbitMatrix U S e he R u z =
      (‖nativeFieldAct U S e he hp D q hD (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2:ℝ) := by
  let v := nativeOrbitSmooth U S e he hp m u hu (-z)
  let F := nativeFieldAct U S e he hp B p hB
  let G := nativeFieldAct U S e he hp D q hD
  let P := scaledCut U S e he m (Nat.cast_nonneg m)
  have hv : P (v:Hilbert U S e he) = v := nativeOrbit_aux_fixed U S e he m u hu (-z)
  have hp' := nativeFullProductAgreement U S e he hp B D p q hB hD R m m hTail v hv
  change P (F (G v):Hilbert U S e he)=R.limit U S e he v at hp'
  change ⟪(v:Hilbert U S e he),R.limit U S e he v⟫_ℂ = _
  rw [← hp',← scaledCut_hermitian U S e he m (Nat.cast_nonneg m),hv]
  have hs := congrArg (starRingEnd ℂ) (hAdj (G v) v)
  rw [inner_conj_symm,inner_conj_symm] at hs
  change ⟪(v:Hilbert U S e he),(F (G v):Hilbert U S e he)⟫_ℂ = ⟪(G v:Hilbert U S e he),(G v:Hilbert U S e he)⟫_ℂ at hs
  rw [hs]
  change ⟪(G v:Hilbert U S e he),(G v:Hilbert U S e he)⟫_ℂ =
    ((‖(G v:Hilbert U S e he)‖^2:ℝ):ℂ)
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (G v:Hilbert U S e he)

theorem actualNativeSquareAverage
    (Q : ℕ → H →L[ℂ] H) (C K c : ℝ) (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ i, ‖Q i‖ ≤ C) (hQ : ∀ i, Q i*S.cut (e i*m)=Q i)
    (hf : ∀ n i, (nativePlateauProductBlock S e B D m n m).data i =
      ContinuousLinearMap.adjoint (Q i)*(S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q i))
    (htail : ∀ (n i : ℕ), ‖S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q i-Q i‖ ≤ K/(1+(n:ℝ)))
    (hAdj : ∀ x y : (actualJointSpectrum U S e he hp).resolution.smooth,
      ⟪(nativeFieldAct U S e he hp B p hB x:Hilbert U S e he),(y:Hilbert U S e he)⟫_ℂ =
      ⟪(x:Hilbert U S e he),(nativeFieldAct U S e he hp D q hD y:Hilbert U S e he)⟫_ℂ)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (hOriginal : ∀ᶠ i in (U : Filter ℕ),
      (∫ z, ‖Q i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2 ∂μ) ≤ c*‖u.seq.val i‖^2) :
    0 ≤ (∫ z, ‖nativeFieldAct U S e he hp D q hD (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2 ∂μ) ∧
      (∫ z, ‖nativeFieldAct U S e he hp D q hD (nativeOrbitSmooth U S e he hp m u hu (-z))‖^2 ∂μ) ≤
        c*‖embed U S e he u‖^2 := by
  let R := nativePositiveProduct S e m Q C hC hQ
  have hTail : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n i,
      ‖(nativePlateauProductBlock S e B D m n m).data i-R.data i‖ ≤ C'/(1+(n:ℝ)) :=
    ⟨C*K,by positivity,fun n i => by
      rw [hf]
      change ‖ContinuousLinearMap.adjoint (Q i) *
        (S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q i)-ContinuousLinearMap.adjoint (Q i)*Q i‖ ≤ _
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul (hC i) (htail n i) (norm_nonneg _) hC0).trans_eq (by ring)⟩
  have hNative (i : ℕ) (z : FourMomentum) : nativeOrbitMatrix U S e he R u i z =
      (‖Q i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2:ℝ) := by
    unfold nativeOrbitMatrix R
    change ⟪S.U ((e i)⁻¹ • (-z)) (u.seq.val i),
      ContinuousLinearMap.adjoint (Q i) (Q i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (Q i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i)))
  have hlo : ∀ᶠ i in (U : Filter ℕ), 0 ≤ (∫ z,nativeOrbitMatrix U S e he R u i z ∂μ).re := by
    apply Eventually.of_forall
    intro i
    simp_rw [hNative]
    rw [integral_complex_ofReal,Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _
  have hhi : ∀ᶠ i in (U : Filter ℕ), (∫ z,nativeOrbitMatrix U S e he R u i z ∂μ).re ≤
      c*‖u.seq.val i‖^2 := by
    filter_upwards [hOriginal] with i hi
    simp_rw [hNative]
    rw [integral_complex_ofReal,Complex.ofReal_re]
    exact hi
  have hBound := nativeOrbitIntegral_bound U S e he hp R u μ (actual_probability_tight μ) c hlo hhi
  simp_rw [actualNativeProductOrbit_eq U S e he hp m u hu B D p q hB hD R hTail hAdj] at hBound
  rw [integral_complex_ofReal,Complex.ofReal_re] at hBound
  exact hBound

#print axioms XuGap.ActualUltraPreHilbert.actualNativeSquareAverage
#print axioms XuGap.ActualUltraPreHilbert.nativeOrbit_aux_fixed
#print axioms XuGap.ActualUltraPreHilbert.actualNativeProductOrbit_eq
end ActualUltraPreHilbert
end XuGap
