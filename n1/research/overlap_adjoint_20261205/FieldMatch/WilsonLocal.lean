import WilsonCut

/-!
# Sharp readings and local Bochner integrability before taking the finite part
-/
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

variable {X : ℝ → ℝ → H →L[ℂ] H} {C N t : ℝ} {b n : ℕ}

def wilsonGrowth (X : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∃ (C N : ℝ) (n : ℕ), 0 ≤ C ∧ 0 ≤ N ∧ ∀ t : ℝ, 0 ≤ t → ∀ K : ℝ, 1 ≤ K →
    ‖X t K‖ ≤ C * Real.exp (N*t) * K^n

def wilsonMeasurable (X : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∀ d, 0 < d → AEStronglyMeasurable (fun t => X t d) (volume.restrict (Ioi 0))

theorem wilson_recovery (hc : heatCompatible S X) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hx : ∀ K : ℝ, 1 ≤ K → ‖X t K‖ ≤ C * K^n) (hb : n ≤ b) :
    Tendsto (heatSequence S X b t) atTop (𝓝 (heatOperator S X b t)) ∧
    ‖heatOperator S X b t‖ ≤ (1+4*2^b) * C ∧
    ∀ d, 0 < d → weightedCut S (b+1) d (heatOperator S X b t) = X t d := by
  obtain ⟨Y,hy,price,_⟩ := heat_weighted (b := b) hc ht hC
    (fun K hk => (hx K hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hb) hC))
  rw [heatOperator,hy.limUnder_eq]
  exact ⟨hy,price,fun _ hd => weighted_cut_recover hc ht hy hd⟩

theorem wilson_local (hc : heatCompatible S X) (hx : wilsonGrowth X)
    (hm : wilsonMeasurable X) :
    ∀ᶠ b : ℕ in atTop,
    (∀ t, 0 ≤ t → ∀ d, 0 < d → weightedCut S (b+1) d (heatOperator S X b t) = X t d) ∧
    ∀ t, 0 ≤ t → IntervalIntegrable (heatOperator S X b) volume 0 t := by
  obtain ⟨C,N,n,hC,hN,h⟩ := hx
  filter_upwards [eventually_ge_atTop n] with b hb
  have recov (t : ℝ) (ht : 0 ≤ t) :=
    wilson_recovery hc ht (mul_nonneg hC (Real.exp_pos _).le) (h t ht) hb
  refine ⟨fun t ht => (recov t ht).2.2,fun t ht => ?_⟩
  have meas : AEStronglyMeasurable (heatOperator S X b) (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun j u => heatSequence S X b u j) (fun j => ?_) ?_
    · exact (aestronglyMeasurable_const.mul (hm (2^j) (by positivity))).mul
        aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (recov u (le_of_lt hu)).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hB : IntegrableOn (fun _ : ℝ => (1+4*2^b) * (C * Real.exp (N*t))) (Ioc 0 t) volume :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  refine hB.mono' (meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (recov u hu.1.le).2.1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hN)) hC) (by positivity))

theorem wilson_measurable {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have e : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc 0 (n:ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨n,ht,hn.le⟩
    intro ht
    obtain ⟨_,ht⟩ := mem_iUnion.mp ht
    exact ht.1
  rw [e,aestronglyMeasurable_iUnion_iff]
  exact fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)).mp (h n (Nat.cast_nonneg _))).aestronglyMeasurable

#print axioms XuGap.EnergyUnits.wilson_recovery
#print axioms XuGap.EnergyUnits.wilson_local
#print axioms XuGap.EnergyUnits.wilson_measurable

end EnergyUnits
end XuGap
