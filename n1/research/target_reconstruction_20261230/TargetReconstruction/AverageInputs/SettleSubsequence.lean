import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Almost everywhere convergence along a common subsequence -/

namespace TargetReconstruction.Average.Settle
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {P : Measure S}

/-- Nonnegative functions whose integrals vanish in the limit have a subsequence tending to zero almost everywhere. -/
theorem subsequence (f : ℕ → S → ℝ) (hn : ∀ n s, 0 ≤ f n s)
    (hi : ∀ᶠ n in atTop, Integrable (f n) P)
    (ht : Tendsto (fun n => ∫ s, f n s ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ s ∂P, Tendsto (fun n => f (φ n) s) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hi
  let g := fun n : ℕ => f (n + N)
  have hg (n) : Integrable (g n) P := hN _ (Nat.le_add_left N n)
  have hm : TendstoInMeasure P g atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hg n).aestronglyMeasurable) aestronglyMeasurable_zero ?_
    have hl := ENNReal.tendsto_ofReal (ht.comp (tendsto_add_atTop_nat N))
    rw [ENNReal.ofReal_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    change ENNReal.ofReal (∫ s, g n s ∂P) = eLpNorm (g n - 0) 1 P
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hg n)]
    simp only [g, Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
  obtain ⟨φ, hφ, h⟩ := hm.exists_seq_tendsto_ae
  exact ⟨fun n => φ n + N, fun _ _ hlt => Nat.add_lt_add_right (hφ hlt) N, h⟩

/-- A finite family with vanishing mean square errors converges almost everywhere along one subsequence. -/
theorem simultaneous {ι : Type} [Finite ι] (X : ι → ℕ → S → ℂ) (a : ι → ℂ)
    (h : ∀ i, (∀ᶠ n in atTop, Integrable (fun s => ‖X i n s - a i‖ ^ 2) P) ∧
      Tendsto (fun n => ∫ s, ‖X i n s - a i‖ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ s ∂P, ∀ i, Tendsto (fun n => X i (φ n) s) atTop (𝓝 (a i)) := by
  letI := Fintype.ofFinite ι
  let d := fun i n s => ‖X i n s - a i‖ ^ 2
  let f := fun n s => ∑ i, d i n s
  have hn (i n s) : 0 ≤ d i n s := sq_nonneg _
  have hi : ∀ᶠ n in atTop, ∀ i, Integrable (d i n) P :=
    eventually_all.mpr fun i => (h i).1
  have ht : Tendsto (fun n => ∫ s, f n s ∂P) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum (f := fun i n => ∫ s, d i n s ∂P)
      (a := fun _ => (0 : ℝ)) Finset.univ fun i _ => (h i).2
    rw [Finset.sum_const_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hi] with n hni
    exact (integral_finsetSum Finset.univ (f := fun i => d i n) fun i _ => hni i).symm
  obtain ⟨φ, hφ, ha⟩ := subsequence f (fun n s => Finset.sum_nonneg fun i _ => hn i n s)
    (hi.mono fun n hni => integrable_finsetSum Finset.univ (f := fun i => d i n)
      fun i _ => hni i) ht
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ha] with s hs
  intro i
  have hd : Tendsto (fun n => d i (φ n) s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun n => hn i _ _) fun n =>
        Finset.single_le_sum (f := fun j => d j (φ n) s) (fun j _ => hn j _ _) (Finset.mem_univ i)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [d, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hd.sqrt

end
end TargetReconstruction.Average.Settle
