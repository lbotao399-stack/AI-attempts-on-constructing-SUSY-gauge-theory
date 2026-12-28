import ConeError

/-! # Integrability of the last derivative and the resulting estimate -/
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


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a p : ℝ → G} {f : ℝ → ℂ} {h : ℝ} {r : ℝ → ℝ}
    {L D : ℝ → G →L[ℂ] ℂ}

theorem cone_derivative_integrable
    (ha : ContinuousOn a (Ioc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hd : ContinuousOn D (Icc 0 1))
    (ir : Integrable r cone_interval)
    (hr : ∀ᵐ s ∂cone_interval, s^4 * ‖a s - p s‖ ≤ ‖r s‖) :
    Integrable (fun s : ℝ => (s:ℂ)^4 * D s (a s)) cone_interval := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have v := (show Continuous (fun s : ℝ => (s:ℂ)^4) by fun_prop).continuousOn
      (s := Icc (0:ℝ) 1)
  have w := v.mul (hd.clm_apply hp)
  have j : Integrable (fun s : ℝ => (s:ℂ)^4 * D s (p s)) cone_interval :=
    w.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have b := (v.mono Ioc_subset_Icc_self).mul ((hd.mono Ioc_subset_Icc_self).clm_apply
    (ha.sub (hp.mono Ioc_subset_Icc_self)))
  have g : Integrable (fun s : ℝ => (s:ℂ)^4 * D s (a s - p s)) cone_interval := by
    apply (ir.norm.const_mul K).mono' (b.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with s hc hs
    have m := hK s (Ioc_subset_Icc_self hs)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    refine (mul_le_mul_of_nonneg_left ((D s).le_opNorm _) (pow_nonneg hs.1.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul m hc (mul_nonneg (pow_nonneg hs.1.le _) (norm_nonneg _))
      ((norm_nonneg _).trans m)
  apply (g.add j).congr
  filter_upwards with s
  simp only [Pi.add_apply,map_sub,mul_sub,sub_add_cancel]

theorem cone_estimate
    (ha : ContinuousOn a (Ioc 0 1)) (hp : ContinuousOn p (Icc 0 1))
    (hl : ContinuousOn L (Icc 0 1)) (hd : ContinuousOn D (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) (he : ∀ s ∈ Ioc 0 1, f s = L s (a s))
    (df : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f ((s:ℂ)^4 * D s (a s)) s)
    (ir : Integrable r cone_interval)
    (hr : ∀ᵐ s ∂cone_interval, s^4 * ‖a s - p s‖ ≤ ‖r s‖)
    (hh : h ∈ Ioc (0:ℝ) 1)
    {K : ℝ} (hK : 0 ≤ K) (b : ∀ s ∈ Icc (0:ℝ) 1, 5 * ‖L s‖ + ‖D s‖ ≤ K) :
    ‖f 0 - cone_mean h (fun s => L s (p s)) (fun s => D s (p s))‖ ≤
      (h^5)⁻¹ * K * ∫ s, ‖r s‖ ∂cone_interval := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hh.2
  have m := Measure.restrict_mono (μ := (volume : Measure ℝ))
    (Ioc_subset_Ioc_right (a := (0:ℝ)) hh.2) le_rfl
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le).mpr
    ((cone_derivative_integrable ha hp hd ir hr).mono_measure m)
  have e := cone_identity (g := fun s => D s (a s)) hh.1 (hf.mono sub) i
    (fun s hs => df s ⟨hs.1,hs.2.trans_le hh.2⟩)
  rw [← e]
  apply cone_mean_bound hh hK (cone_test_integrable
    ((hf.mono sub).intervalIntegrable_of_Icc hh.1.le) i)
    (cone_continuous_test hh.1 ((hl.clm_apply hp).mono sub) ((hd.clm_apply hp).mono sub)) ir
  filter_upwards [ae_mono m hr,ae_restrict_mem measurableSet_Ioc] with s hs hx
  have h₁ := Ioc_subset_Ioc_right hh.2 hx
  unfold cone_test
  rw [he s h₁]
  exact (cone_close (l := L s) (d := D s) hx hh.2 hs).trans
    (mul_le_mul_of_nonneg_right (b _ (Ioc_subset_Icc_self h₁)) (norm_nonneg _))

#print axioms XuGap.EnergyUnits.cone_derivative_integrable
#print axioms XuGap.EnergyUnits.cone_estimate

end EnergyUnits
end XuGap
