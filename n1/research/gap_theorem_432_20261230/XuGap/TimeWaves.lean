import XuGap.TimeFrequency

/-!
# Single field spectral support from simple functions of each generator

Use the finite interval calculus of the two time groups separately.
No bounded variation assumption on a two-variable spectral bimeasure.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem timePhase_mul (x y t : ℝ) :
    timePhase x t * timePhase (-y) t = timePhase (x-y) t := by
  unfold timePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem timePhase_integrable (f : TimeTest) (z : ℝ) :
    Integrable (fun t => f t * timePhase z t) :=
  f.integrable.norm.mono' (f.continuous.mul (timePhase_cont z)).aestronglyMeasurable
    (Eventually.of_forall fun t => by simp [timePhase_norm])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure SimpleEnergy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℕ) where
  size : ℕ → ℕ
  value : ℕ → ℕ → ℝ
  interval : ∀ n i, value n i ∈ Set.Icc (j:ℝ) (j+1)
  proj : ℕ → ℕ → H →L[ℂ] H

variable {j k : ℕ}

def SimpleEnergy.wave (a : SimpleEnergy H j) (n : ℕ) (t : ℝ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range (a.size n), timePhase (a.value n i) t • a.proj n i

theorem SimpleEnergy.cont (a : SimpleEnergy H j) (n : ℕ) :
    Continuous (a.wave n) :=
  continuous_finsetSum _ (fun i _ => (timePhase_cont (a.value n i)).smul continuous_const)

theorem SimpleEnergy.expand (a : SimpleEnergy H j) (b : SimpleEnergy H k)
    (A : H →L[ℂ] H) (n : ℕ) (t : ℝ) :
    a.wave n t * A * b.wave n (-t) =
      ∑ p ∈ (Finset.range (a.size n)) ×ˢ (Finset.range (b.size n)),
        timePhase (a.value n p.1 - b.value n p.2) t •
          (a.proj n p.1 * A * b.proj n p.2) := by
  rw [Finset.sum_product, SimpleEnergy.wave, SimpleEnergy.wave,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he (x : ℝ) : timePhase x (-t) = timePhase (-x) t := by
    simp [timePhase]
  rw [he,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,timePhase_mul]

variable [CompleteSpace H]

theorem SimpleEnergy.integral_zero (a : SimpleEnergy H j) (b : SimpleEnergy H k)
    (A : H →L[ℂ] H) (n : ℕ) (f : TimeTest)
    (h : ∀ x ∈ Set.Icc (j:ℝ) (j+1), ∀ y ∈ Set.Icc (k:ℝ) (k+1), timeFreq f (x-y) = 0) :
    (∫ t, f t • (a.wave n t * A * b.wave n (-t))) = 0 := by
  simp_rw [SimpleEnergy.expand, Finset.smul_sum,smul_smul]
  rw [integral_finsetSum _ (fun p _ => (timePhase_integrable f _).smul_const _)]
  apply Finset.sum_eq_zero
  intro p _
  rw [integral_smul_const]
  have hh := h _ (a.interval n p.1) _ (b.interval n p.2)
  rw [timeFreq] at hh
  rw [hh,zero_smul]

/-- A bounded interval spectrum supplied through simple Borel calculus. -/
structure IntervalGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℕ) extends SimpleEnergy H j where
  actual : ℝ → H →L[ℂ] H
  contract : ∀ n t, ‖toSimpleEnergy.wave n t‖ ≤ 1
  realize : ∀ t, Tendsto (fun n => toSimpleEnergy.wave n t) atTop (𝓝 (actual t))

theorem IntervalGroup.integral_zero (a : IntervalGroup H j) (b : IntervalGroup H k)
    (A : H →L[ℂ] H) (f : TimeTest)
    (h : ∀ x ∈ Set.Icc (j:ℝ) (j+1), ∀ y ∈ Set.Icc (k:ℝ) (k+1), timeFreq f (x-y) = 0) :
    (∫ t, f t • (a.actual t * A * b.actual (-t))) = 0 := by
  have hc (n : ℕ) : Continuous (fun t => f t • (a.wave n t * A * b.wave n (-t))) :=
    f.continuous.smul (((a.cont n).mul continuous_const).mul ((b.cont n).comp continuous_neg))
  have hm (n : ℕ) (t : ℝ) :
      ‖f t • (a.wave n t * A * b.wave n (-t))‖ ≤ ‖f t‖ * ‖A‖ := by
    refine (norm_smul (f t) (a.wave n t * A * b.wave n (-t))).trans_le ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (b.contract n (-t))).trans ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (a.contract n t))))
  have lim := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t => f t • (a.wave n t * A * b.wave n (-t)))
    (f := fun t => f t • (a.actual t * A * b.actual (-t))) (fun t => ‖f t‖ * ‖A‖)
    (fun n => (hc n).aestronglyMeasurable) (f.integrable.norm.mul_const _)
    (fun n => Eventually.of_forall (hm n)) (Eventually.of_forall fun t =>
      tendsto_const_nhds.smul (((a.realize t).mul tendsto_const_nhds).mul (b.realize (-t))))
  simp_rw [a.toSimpleEnergy.integral_zero b.toSimpleEnergy A _ f h] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

end XuGap
