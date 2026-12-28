import FixedVacuum

/-! # The full reflected reading is determined by its compressed readings -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

omit [CompleteSpace H] in
theorem fixed_semigroup (S : JointSpectrum H) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    S.read (euclidean_wave (s+u,0)) =
      S.read (euclidean_wave (s,0)) * S.read (euclidean_wave (u,0)) := by
  rw [← S.mul (euclidean_bounded _) (euclidean_bounded _)]
  apply congrArg S.read
  funext p
  simp [euclidean_wave,translationWave,timePhase,abs_of_nonneg hs,abs_of_nonneg hu,
    abs_of_nonneg (add_nonneg hs hu),neg_add,add_mul,Real.exp_add,mul_comm]

omit [CompleteSpace H] in
theorem fixed_antitone (S : JointSpectrum H) (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (t K : ℝ) :
    Antitone (fun s => fixedReading S Ω R t (max 0 s) K) := by
  intro s u h
  have e := max_le_max_left (0:ℝ) h
  let d := max 0 u - max 0 s
  have dp : 0 ≤ d := sub_nonneg.mpr e
  have cost : ‖S.read (euclidean_wave (d,0))‖ ≤ 1 := by
    apply S.cost (euclidean_bounded _)
    intro p
    rw [euclidean_wave,show translationWave (0, ((d,0):FourMomentum).2) p = 1 by
      simp [translationWave,timePhase],mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (le_max_right _ _)
  change fixedReading S Ω R t (max 0 u) K ≤ fixedReading S Ω R t (max 0 s) K
  rw [fixedReading,fixedReading,show max 0 u = d + max 0 s by unfold d; ring,
    fixed_semigroup S dp (le_max_left _ _),ContinuousLinearMap.mul_apply]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((S.read _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) cost)) 2

omit [CompleteSpace H] in
theorem fixed_reading_limit (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    {t s B : ℝ} (ht : 0 ≤ t) (h : ∀ K, 1 ≤ K → fixedReading S Ω R t s K ≤ B) :
    Tendsto (fixedReading S Ω R t s) atTop (𝓝 (limUnder atTop (fixedReading S Ω R t s))) ∧
      limUnder atTop (fixedReading S Ω R t s) ∈ Icc 0 B := by
  let f := fun K => fixedReading S Ω R t s (max 1 K)
  have mon : Monotone f :=
    fun _ _ hk => fixed_reading_mono hg hc ht (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le_max_left _ hk) s
  have up : BddAbove (range f) := ⟨B,by
    rintro _ ⟨K,rfl⟩
    exact h _ (le_max_left _ _)⟩
  have l : Tendsto (fixedReading S Ω R t s) atTop (𝓝 (⨆ i, f i)) := by
    refine (tendsto_atTop_ciSup mon up).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    unfold f
    rw [max_eq_right hK]
  rw [l.limUnder_eq]
  exact ⟨l,ge_of_tendsto l (Eventually.of_forall fun _ => sq_nonneg _),
    le_of_tendsto l ((eventually_ge_atTop 1).mono h)⟩

#print axioms XuGap.EnergyUnits.fixed_semigroup
#print axioms XuGap.EnergyUnits.fixed_antitone
#print axioms XuGap.EnergyUnits.fixed_reading_limit

end EnergyUnits
end XuGap
