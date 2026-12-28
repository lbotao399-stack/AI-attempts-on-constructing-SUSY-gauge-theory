import XuGap.ActualFiniteBandUltralimitMeasureMass

/-! The scalar measure of the actual finite-band limit is supported
on the true forward cone. Compact exhaustion avoids any illicit
limit of discontinuous indicators. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

def coneOutsidePlateau (n : ℕ) : C_c(FourMomentum, ℝ) where
  toContinuousMap := ⟨fun p => ballPlateau (n:ℝ) p * max 0 (min 1 ((n+1:ℝ)*(‖p.2‖-p.1))), by fun_prop⟩
  hasCompactSupport' := by
    apply (ballPlateau (n:ℝ)).hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    apply subset_closure
    change ballPlateau (n:ℝ) p * max 0 (min 1 ((n+1:ℝ)*(‖p.2‖-p.1))) ≠ 0 at hp
    exact fun h => hp (by rw [h,zero_mul])

theorem coneOutsidePlateau_nonneg (n : ℕ) (p : FourMomentum) : 0 ≤ coneOutsidePlateau n p := by
  change 0 ≤ ballPlateau (n:ℝ) p * max 0 (min 1 ((n+1:ℝ)*(‖p.2‖-p.1)))
  exact mul_nonneg (ballPlateau_bounds _ _).1 (le_max_left _ _)

theorem coneOutsidePlateau_zero (n : ℕ) (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
    coneOutsidePlateau n p = 0 := by
  change ballPlateau (n:ℝ) p * max 0 (min 1 ((n+1:ℝ)*(‖p.2‖-p.1))) = 0
  have hh : ((n+1:ℝ)*(‖p.2‖-p.1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr hp)
  rw [max_eq_left ((min_le_right _ _).trans hh),mul_zero]

theorem coneOutsidePlateau_read_zero (n : ℕ) :
    ccRead U S e he (coneOutsidePlateau n) = 0 := by
  have hz : BoundedSymbol (fun _ : FourMomentum => (0:ℂ)) :=
    ⟨measurable_const,0,by simp⟩
  have h0 : ∀ p : FourMomentum, ‖(0:ℂ)‖ ≤ (0:ℝ) := by simp
  unfold ccRead readBounded
  rw [auxRead_future_eq U S e he (ccSymbol_bounded (coneOutsidePlateau n))
    hz (Classical.choose_spec (ccSymbol_bounded (coneOutsidePlateau n)).2)
    h0 (fun p hp => by simp [ccSymbol,coneOutsidePlateau_zero n p hp])]
  apply ContinuousLinearMap.ext
  intro x
  have h := auxRead_bound U S e he (fun _ => (0:ℂ)) hz 0 h0 x
  simp only [zero_mul] at h
  simpa using norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

def coneOutsideCompact (n : ℕ) : Set FourMomentum :=
  closedBall 0 (n:ℝ) ∩ {p | 1/(n+1:ℝ) ≤ ‖p.2‖-p.1}

theorem coneOutsideCompact_isCompact (n : ℕ) : IsCompact (coneOutsideCompact n) := by
  unfold coneOutsideCompact
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_snd.norm.sub continuous_fst))

theorem coneOutsidePlateau_one (n : ℕ) (p : FourMomentum) (hp : p ∈ coneOutsideCompact n) :
    coneOutsidePlateau n p = 1 := by
  change ballPlateau (n:ℝ) p * max 0 (min 1 ((n+1:ℝ)*(‖p.2‖-p.1))) = 1
  have hpos : 0 < (n+1:ℝ) := by positivity
  have h : 1 ≤ (n+1:ℝ)*(‖p.2‖-p.1) := by
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp hp.2
  rw [ballPlateau_one _ _ hp.1,min_eq_left h,max_eq_right (by norm_num),one_mul]

theorem actualLimitMeasure_outsideCompact_zero (x : Hilbert U S e he) (n : ℕ) :
    actualLimitMeasure U S e he x (coneOutsideCompact n) = 0 := by
  apply le_antisymm _ (zero_le _)
  unfold actualLimitMeasure
  have h := RealRMK.rieszMeasure_le_of_eq_one (scalarFunctional_nonneg U S e he x)
    (coneOutsidePlateau_nonneg n) (coneOutsideCompact_isCompact n) (coneOutsidePlateau_one n)
  change _ ≤ ENNReal.ofReal ((⟪x,ccRead U S e he (coneOutsidePlateau n) x⟫_ℂ).re) at h
  simpa [coneOutsidePlateau_read_zero U S e he] using h

theorem actualLimitMeasure_future (x : Hilbert U S e he) :
    actualLimitMeasure U S e he x {p | p.1 < ‖p.2‖} = 0 := by
  have hu : {p : FourMomentum | p.1 < ‖p.2‖} ⊆ ⋃ n, coneOutsideCompact n := by
    intro p hp
    have hd : 0 < ‖p.2‖-p.1 := sub_pos.mpr hp
    obtain ⟨n,hn⟩ := exists_nat_ge (max ‖p‖ (1/(‖p.2‖-p.1)))
    apply mem_iUnion.mpr
    refine ⟨n,?_,?_⟩
    · change dist p 0 ≤ (n:ℝ)
      simpa using (le_max_left ‖p‖ (1/(‖p.2‖-p.1))).trans hn
    · have hh : 1 ≤ (‖p.2‖-p.1)*(n:ℝ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hd).mp ((le_max_right ‖p‖ (1/(‖p.2‖-p.1))).trans hn)
      have hnpos : 0 < (n+1:ℝ) := by positivity
      change 1/(n+1:ℝ) ≤ ‖p.2‖-p.1
      apply (div_le_iff₀ hnpos).mpr
      linarith
  apply le_antisymm _ (zero_le _)
  calc
    _ ≤ actualLimitMeasure U S e he x (⋃ n, coneOutsideCompact n) := measure_mono hu
    _ ≤ ∑' n, actualLimitMeasure U S e he x (coneOutsideCompact n) := measure_iUnion_le _
    _ = 0 := by simp [actualLimitMeasure_outsideCompact_zero U S e he]


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.coneOutsidePlateau_nonneg
#print axioms XuGap.ActualUltraPreHilbert.coneOutsidePlateau_zero
#print axioms XuGap.ActualUltraPreHilbert.coneOutsidePlateau_read_zero
#print axioms XuGap.ActualUltraPreHilbert.coneOutsideCompact_isCompact
#print axioms XuGap.ActualUltraPreHilbert.coneOutsidePlateau_one
#print axioms XuGap.ActualUltraPreHilbert.actualLimitMeasure_outsideCompact_zero
#print axioms XuGap.ActualUltraPreHilbert.actualLimitMeasure_future
end XuGap
