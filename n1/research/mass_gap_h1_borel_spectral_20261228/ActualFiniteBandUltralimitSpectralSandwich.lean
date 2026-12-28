import XuGap.ActualFiniteBandUltralimitBorelContinuous

/-! Actual finite-band spectral bridge; no componentwise Borel
identification at discontinuities is assumed. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

def upperEnergyRamp (L : ℝ) (n : ℕ) (p : FourMomentum) : ℂ :=
  (max 0 (min 1 (1+(n+1:ℝ)*(L-p.1))) : ℝ)

theorem upperEnergyRamp_continuous (L : ℝ) (n : ℕ) : Continuous (upperEnergyRamp L n) := by
  unfold upperEnergyRamp
  exact Complex.continuous_ofReal.comp (by fun_prop)

theorem upperEnergyRamp_bounds (L : ℝ) (n : ℕ) (p : FourMomentum) :
    ‖upperEnergyRamp L n p‖ ≤ 1 := by
  rw [upperEnergyRamp,Complex.norm_real,Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_left _ _)

theorem upperEnergyRamp_bounded (L : ℝ) (n : ℕ) : BoundedSymbol (upperEnergyRamp L n) :=
  ⟨(upperEnergyRamp_continuous L n).measurable,1,upperEnergyRamp_bounds L n⟩

theorem upperEnergyRamp_one (L : ℝ) (n : ℕ) (p : FourMomentum) (hp : p.1 ≤ L) :
    upperEnergyRamp L n p = 1 := by
  unfold upperEnergyRamp
  have h : 1 ≤ 1+(n+1:ℝ)*(L-p.1) := by
    linarith [mul_nonneg (show 0 ≤ (n+1:ℝ) by positivity) (sub_nonneg.mpr hp)]
  rw [min_eq_left h,max_eq_right (by norm_num),Complex.ofReal_one]

theorem upperEnergyRamp_zero (L : ℝ) (n : ℕ) (p : FourMomentum)
    (hp : L+1/(n+1:ℝ) ≤ p.1) : upperEnergyRamp L n p = 0 := by
  unfold upperEnergyRamp
  have hpos : 0 < (n+1:ℝ) := by positivity
  have h : 1/(n+1:ℝ) ≤ p.1-L := by linarith
  have hh := (div_le_iff₀ hpos).mp h
  have hz : 1+(n+1:ℝ)*(L-p.1) ≤ 0 := by nlinarith
  rw [max_eq_left ((min_le_right _ _).trans hz),Complex.ofReal_zero]

theorem upperEnergyRamp_tendsto (L : ℝ) (p : FourMomentum) :
    Tendsto (fun n => upperEnergyRamp L n p) atTop (𝓝 (energySymbol L p)) := by
  by_cases h : p.1 ≤ L
  · rw [energySymbol,if_pos h]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (upperEnergyRamp_one L n p h).symm)
  · rw [energySymbol,if_neg h]
    apply tendsto_const_nhds.congr'
    have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (eventually_lt_nhds (show 0 < p.1-L by linarith))] with n hn
    exact (upperEnergyRamp_zero L n p (by linarith)).symm

theorem actualAuxCut_as_read (L : ℝ) (hL : 0 ≤ L) (hp : ∀ n, 0 < e n) :
    readBounded U S e he (energySymbol L) (energySymbol_bounded L) = scaledCut U S e he L hL := by
  rw [readBounded_eq U S e he _ _ 1 (energySymbol_unit L)]
  exact auxRead_cut U S e he L hL hp

theorem actualAuxCut_left_sandwich (T : JointSpectrum (Hilbert U S e he))
    (hr : ∀ f (hf : BoundedSymbol f), Continuous f → T.read f = readBounded U S e he f hf)
    (L : ℝ) (hL : 0 ≤ L) (hp : ∀ n, 0 < e n) :
    T.cut L * scaledCut U S e he L hL = scaledCut U S e he L hL := by
  apply ContinuousLinearMap.ext
  intro x
  let y := scaledCut U S e he L hL x
  have ht := T.strong (fun n => upperEnergyRamp L n) (energySymbol L)
    (upperEnergyRamp_bounded L) (energySymbol_bounded L)
    (K := 2) (fun n p => (norm_sub_le _ _).trans (by
      linarith [upperEnergyRamp_bounds L n p,energySymbol_unit L p]))
    (upperEnergyRamp_tendsto L) y
  have hfix (n : ℕ) : T.read (upperEnergyRamp L n) y = y := by
    rw [hr _ _ (upperEnergyRamp_continuous L n)]
    unfold y
    rw [← actualAuxCut_as_read U S e he L hL hp,← ContinuousLinearMap.mul_apply,
      ← readBounded_product U S e he (upperEnergyRamp_bounded L n) (energySymbol_bounded L)]
    have hEq : (fun p => upperEnergyRamp L n p*energySymbol L p) = energySymbol L := by
      funext p
      by_cases h : p.1 ≤ L
      · simp [energySymbol,h,upperEnergyRamp_one L n p h]
      · simp [energySymbol,h]
    rw [readBounded_congr U S e he _ (energySymbol_bounded L) hEq]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hfix n).symm))

theorem actualAuxCut_right_sandwich (T : JointSpectrum (Hilbert U S e he))
    (hr : ∀ f (hf : BoundedSymbol f), Continuous f → T.read f = readBounded U S e he f hf)
    (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) (hp : ∀ n, 0 < e n) :
    scaledCut U S e he (L+δ) (by linarith) * T.cut L = T.cut L := by
  apply ContinuousLinearMap.ext
  intro x
  let P := scaledCut U S e he (L+δ) (by linarith)
  have ht := T.strong (fun n => upperEnergyRamp L n) (energySymbol L)
    (upperEnergyRamp_bounded L) (energySymbol_bounded L)
    (K := 2) (fun n p => (norm_sub_le _ _).trans (by
      linarith [upperEnergyRamp_bounds L n p,energySymbol_unit L p]))
    (upperEnergyRamp_tendsto L) x
  have hPt := P.continuous.continuousAt.tendsto.comp ht
  have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : ∀ᶠ n : ℕ in atTop, P (T.read (upperEnergyRamp L n) x) = T.read (upperEnergyRamp L n) x := by
    filter_upwards [hlim.eventually (eventually_lt_nhds hδ)] with n hn
    rw [hr _ _ (upperEnergyRamp_continuous L n)]
    unfold P
    rw [← actualAuxCut_as_read U S e he (L+δ) (by linarith) hp,← ContinuousLinearMap.mul_apply,
      ← readBounded_product U S e he (energySymbol_bounded (L+δ)) (upperEnergyRamp_bounded L n)]
    have hEq : (fun p => energySymbol (L+δ) p*upperEnergyRamp L n p) = upperEnergyRamp L n := by
      funext p
      by_cases h : p.1 ≤ L+δ
      · simp [energySymbol,h]
      · simp [energySymbol,h,upperEnergyRamp_zero L n p (by linarith)]
    rw [readBounded_congr U S e he _ (upperEnergyRamp_bounded L n) hEq]
  exact tendsto_nhds_unique (hPt.congr' heq) ht

theorem hermitian_product_reverse (A B C : Hilbert U S e he →L[ℂ] Hilbert U S e he)
    (hA : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (hB : ∀ x y, ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ)
    (hC : ∀ x y, ⟪C x,y⟫_ℂ = ⟪x,C y⟫_ℂ)
    (h : A*B=C) : B*A=C := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right (𝕜 := ℂ)
  intro y
  rw [ContinuousLinearMap.mul_apply,hB,hA,← ContinuousLinearMap.mul_apply,h,← hC]

theorem actualAuxCut_sandwich_reverse (T : JointSpectrum (Hilbert U S e he))
    (hr : ∀ f (hf : BoundedSymbol f), Continuous f → T.read f = readBounded U S e he f hf)
    (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) (hp : ∀ n, 0 < e n) :
    scaledCut U S e he L hL * T.cut L = scaledCut U S e he L hL ∧
      T.cut L * scaledCut U S e he (L+δ) (by linarith) = T.cut L := by
  constructor
  · exact hermitian_product_reverse U S e he _ _ _ (T.cut_band L).hermitian
      (scaledCut_hermitian U S e he L hL) (scaledCut_hermitian U S e he L hL)
      (actualAuxCut_left_sandwich U S e he T hr L hL hp)
  · exact hermitian_product_reverse U S e he _ _ _
      (scaledCut_hermitian U S e he (L+δ) (by linarith))
      (T.cut_band L).hermitian (T.cut_band L).hermitian
      (actualAuxCut_right_sandwich U S e he T hr L δ hL hδ hp)


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.upperEnergyRamp_continuous
#print axioms XuGap.ActualUltraPreHilbert.upperEnergyRamp_bounds
#print axioms XuGap.ActualUltraPreHilbert.upperEnergyRamp_bounded
#print axioms XuGap.ActualUltraPreHilbert.upperEnergyRamp_one
#print axioms XuGap.ActualUltraPreHilbert.upperEnergyRamp_zero
#print axioms XuGap.ActualUltraPreHilbert.upperEnergyRamp_tendsto
#print axioms XuGap.ActualUltraPreHilbert.actualAuxCut_as_read
#print axioms XuGap.ActualUltraPreHilbert.actualAuxCut_left_sandwich
#print axioms XuGap.ActualUltraPreHilbert.actualAuxCut_right_sandwich
#print axioms XuGap.ActualUltraPreHilbert.hermitian_product_reverse
#print axioms XuGap.ActualUltraPreHilbert.actualAuxCut_sandwich_reverse
end XuGap
