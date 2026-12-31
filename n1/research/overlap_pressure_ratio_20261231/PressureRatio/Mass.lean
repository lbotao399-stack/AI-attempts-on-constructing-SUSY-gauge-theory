import PressureRatio.Area

/-! A low pressure set inside the actual compact strip is measurable. Estimate its size by separating off its complement before integration. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem mass_on {I E : Set ℝ} {f : ℝ → ℝ} [IsFiniteMeasure (volume.restrict I)]
    (m : MeasurableSet I) (k : MeasurableSet E) (sub : E ⊆ I)
    (hi : IntegrableOn f I) {δ : ℝ} (h : 0 < δ)
    (upper : ∀ x ∈ I, f x ≤ 1) (low : ∀ x ∈ I, x ∉ E → f x ≤ δ) :
    (∫ x in I, f x) ≤ volume.real I * δ + volume.real E := by
  have b : IntegrableOn (fun _ => δ) I := integrable_const _
  have a : IntegrableOn (E.indicator (fun _ => (1:ℝ))) I :=
    (integrable_const (1 : ℝ)).indicator k
  have t : ∀ x ∈ I, f x ≤ δ + E.indicator (fun _ => (1:ℝ)) x := by
    intro x hx
    by_cases he : x ∈ E
    · rw [Set.indicator_of_mem he]
      exact (upper x hx).trans (le_add_of_nonneg_left h.le)
    · rw [Set.indicator_of_not_mem he,add_zero]
      exact low x hx he
  have u := setIntegral_mono_on hi (b.add a) m t
  simp only [Pi.add_apply] at u
  rw [integral_add b a, setIntegral_indicator k, inter_eq_right.mpr sub, setIntegral_const,
    setIntegral_const, smul_eq_mul,smul_eq_mul,mul_one] at u
  exact u

theorem sublevel_closed (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (B : ℝ) (i N : ℕ) :
    IsClosed {x | x ∈ window F C ∧ ZP F x i N ≤ B * ZA F x i N} := by
  obtain ⟨_,s⟩ := size
  obtain ⟨a,p,_⟩ := s i N
  have i₁ := (p.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
  have i₂ := (a.continuousOn.comp Complex.continuous_ofReal.continuousOn (inside S)).norm
  let W := window F C
  have h : IsClosed {x | x ∈ W ∧ ‖S.FP i N x‖ ≤ B * ‖S.F i N x‖} :=
    isClosed_Icc.isClosed_le (i₁.mono (window_sub hc width))
      ((continuousOn_const (c := B)).mul (i₂.mono (window_sub hc width)))
  convert h using 1
  ext x
  simp only [mem_setOf_eq,W]
  refine and_congr_right fun hx => ?_
  have k := window_sub hc width hx
  rw [norm_FP k,norm_F k,mul_left_comm B,mul_le_mul_iff_of_pos_left (Real.exp_pos _)]

end PressureRatio

#print axioms PressureRatio.mass_on
#print axioms PressureRatio.sublevel_closed
