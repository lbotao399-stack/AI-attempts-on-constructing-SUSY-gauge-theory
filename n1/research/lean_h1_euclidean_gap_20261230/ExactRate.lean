import WordGap

/-!
# The invariant-mass endpoint is the exact common decay rate

An atom at the threshold is allowed. The proof recovers closed low bands
only below the threshold and takes the limit in inequalities.
-/
noncomputable section
open Filter Topology Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.ae_jointSupport (v : H) :
    ∀ᵐ p ∂S.μ v, p ∈ jointSupport S.μ := by
  have h : ∀ᵐ p ∂S.μ v, ∀ U ∈ countableBasis FourMomentum, S.μ v U = 0 → p ∉ U := by
    rw [ae_ball_iff (countable_countableBasis _)]
    intro U _
    by_cases hu : S.μ v U = 0
    · have hn : ∀ᵐ p ∂S.μ v, p ∉ U := by simpa only [ae_iff, not_not, setOf_mem_eq] using hu
      exact hn.mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hu h).elim
  filter_upwards [h] with p hp
  intro U ho hU
  obtain ⟨V,hV,hpV,sub⟩ :=
    (isBasis_countableBasis FourMomentum).exists_subset_of_mem_open hU ho
  exact ⟨v, fun h0 => hp V hV (measure_mono_null sub h0) hpV⟩

theorem JointSpectrum.flat_below_mass {e d : ℝ} (hd : 0 ≤ d) (hde : d < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) :
    S.cut d = S.cut 0 := by
  ext v
  have zero : (∫ p, ‖energySymbol d p - energySymbol 0 p‖^2 ∂S.μ v) = 0 := by
    refine Eq.trans (b := ∫ _ : FourMomentum, (0 : ℝ) ∂S.μ v) ?_ (by simp)
    apply integral_congr_ae
    filter_upwards [S.ae_jointSupport v] with p hp
    rcases mass p hp with rfl | m
    · simp [energySymbol, hd]
    have ht : d < p.1 := by
      have fn := (norm_nonneg _).trans (S.support_future p hp)
      by_contra! bad
      nlinarith [sq_nonneg ‖p.2‖, pow_le_pow_left₀ fn bad 2]
    simp [energySymbol, not_le.mpr ht, not_le.mpr (hd.trans_lt ht)]
  rw [← S.square ((energySymbol_bounded d).diff (energySymbol_bounded 0)) v,
    S.sub (energySymbol_bounded d) (energySymbol_bounded 0), ContinuousLinearMap.sub_apply,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at zero
  exact zero

variable [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (Z : ContinuumSector S L ι)

theorem ContinuumSector.word_iff_mass {e : ℝ} (he : 0 < e) :
    Z.wordDecay e ↔ ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  constructor
  · intro h p hp
    by_cases h0 : p = 0
    · exact Or.inl h0
    right
    have lim : Tendsto (fun d : ℝ => d^2) (𝓝[<] e) (𝓝 (e^2)) :=
      (continuous_id.pow 2).continuousWithinAt
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT he] with d hd
    exact (((Z.mass_of_wordDecay hd.1 hd.2 h).2.2.2.2.2 p hp).resolve_left h0).2
  intro mass
  apply Z.word_read.mpr
  intro v _
  refine ⟨‖v‖ * ‖v‖, (Eventually.of_forall fun n => ?_).frequently⟩
  have lim : Tendsto (fun d : ℝ => ‖v‖ * ‖v‖ * Real.exp (-d) ^ ((n+1)+(n+1)))
      (𝓝[<] e) (𝓝 (‖v‖ * ‖v‖ * Real.exp (-e) ^ ((n+1)+(n+1)))) :=
    (show Continuous (fun d : ℝ => ‖v‖ * ‖v‖ * Real.exp (-d) ^ ((n+1)+(n+1))) by
      fun_prop).continuousWithinAt
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT he] with d hd
  rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_assoc, mul_comm ‖v‖ (Real.exp _ ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have flat := S.flat_below_mass hd.1.le hd.2 mass
  exact ((S.buffer ^ ((n+1)+(n+1)) - S.cut 0).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (S.buffer_iterates flat (n+1+n)) (norm_nonneg _))

#print axioms XuGap.JointSpectrum.ae_jointSupport
#print axioms XuGap.JointSpectrum.flat_below_mass
#print axioms XuGap.ContinuumSector.word_iff_mass
end XuGap
