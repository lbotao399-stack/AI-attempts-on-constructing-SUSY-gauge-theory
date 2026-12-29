import XuGap.Sprint14Torus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-! The raw shift uses the same history as the unaveraged vector. For
each fixed output/spin/color component the fine index is the SECOND
index of the retained matrix. No absolute expansion of the Local row. -/
namespace XuGap.Sprint14

open MeasureTheory
noncomputable section

variable {H V τ : Type*} [MeasurableSpace H] [NormedAddCommGroup V]
variable {n : ℕ}

/-- A deterministic envelope on each multiplier can be used inside the
one original integral. The result includes integrability of the sum. -/
theorem historyBound {ι : Type*} [Fintype ι] (μ : Measure H)
    (T : ι → H → V) (S : H → V) (hS : AEStronglyMeasurable S μ)
    {b c : ℝ} (hb : 0 ≤ b)
    (hint : ∀ i, Integrable (T i) μ)
    (ht : ∀ i, (∫ h, ‖T i h‖ ∂μ) ≤ c)
    (hdom : ∀ h, ‖S h‖ ≤ ∑ i, b * ‖T i h‖) :
    Integrable S μ ∧ (∫ h, ‖S h‖ ∂μ) ≤ Fintype.card ι * (b * c) := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset ι)) :
      Integrable (fun h => b * ‖T i h‖) μ := (hint i).norm.const_mul _
  have hs := integrable_finset_sum _ hi
  have iS := hs.mono' hS (ae_of_all μ hdom)
  refine ⟨iS, (integral_mono iS.norm hs hdom).trans ?_⟩
  rw [integral_finset_sum _ hi]
  refine (Finset.sum_le_sum (g := fun _ => b*c) ?_).trans_eq ?_
  · intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ht i) hb
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- There is no row-sum estimate in the hypothesis. -/
theorem entryFromColumn [Fintype τ] (B : τ → Site n → ℂ) {b : ℝ}
    (hc : ∀ y, (∑ j, ‖B j y‖) ≤ b) (j : τ) (y : Site n) :
    ‖B j y‖ ≤ b := by
  exact (Finset.single_le_sum (f := fun k => ‖B k y‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (hc y)

/-- A sharp direction check on an algebraic test matrix. With one output,
the sum over all fine indices really can cost the full volume even under
the corresponding counting-space ℓ² budget. -/
theorem columnControl (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    let B : Unit → Site n → ℝ := fun _ _ => r
    (∀ y, (∑ j, ‖B j y‖) = r) ∧
    (∑ y, ‖B () y‖) = (n : ℝ)^4 * r ∧
    (∑ y, ‖B () y‖^2) = ((n : ℝ)^2 * r)^2 := by
  simp [Real.norm_of_nonneg hr, siteCount]
  ring

variable [NormedSpace ℂ V]

/-- The local argument is tested with one arbitrary deterministic profile
for each fixed fine coordinate. In particular m can be a genuine near
or far mask. σ is the cost of the permitted spectator, in spacing units. -/
theorem rawSplit [Fintype τ] (μ : Measure H) (j : τ) (B : H → τ → Site n → ℂ)
    (T : Site n → (Site n → ℝ) → H → V) (m : Site n → Site n → ℝ)
    {a d K L ε η σ : ℝ} (ha : 0 < a) (hd : d = n*a) (hK : 0 ≤ K)
    (hm : ∀ y x, |m y x| ≤ 1)
    (hc : ∀ h y, (∑ k, ‖B h k y‖) ≤ K * a ^ (5/2 - ε))
    (hint : ∀ y w, (∀ x, |w x| ≤ 1) → Integrable (T y w) μ)
    (hL : ∀ y w, (∀ x, |w x| ≤ 1) →
      (∫ h, ‖T y w h‖ ∂μ) ≤ L * a ^ (9/5 - η - σ))
    (hs : AEStronglyMeasurable (fun h => ∑ y, ((a : ℂ) * B h j y) • T y (m y) h) μ) :
    let S := fun h => ∑ y, ((a : ℂ) * B h j y) • T y (m y) h
    Integrable S μ ∧
    (∫ h, ‖S h‖ ∂μ) ≤ d^4 * K * L * a ^ (13/10 - ε - η - σ) := by
  let b := a * (K * a ^ (5/2 - ε))
  have bound := historyBound μ (fun y => T y (m y)) _ hs (b := b)
    (by unfold b; positivity) (fun y => hint y _ (hm y)) (fun y => hL y _ (hm y))
    (by
      intro h
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro y _
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (entryFromColumn (B h) (hc h) j y) ha.le)
        (norm_nonneg _))
  refine ⟨bound.1, bound.2.trans_eq ?_⟩
  unfold b
  rw [physicalCount ha hd, show 13/10 - ε - η - σ =
    (-4 : ℝ) + (1 + (5/2 - ε)) + (9/5 - η - σ) by ring,
    Real.rpow_add ha, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one]
  ring

/-- After rawRegister the remaining multiplication is LocalRead with
l=0. This bound keeps the extra physical a. -/
theorem rawLocal (μ : Measure H) (T : H → V)
    {a L η σ : ℝ} (ha : 0 < a)
    (hi : Integrable T μ)
    (h : (∫ x, ‖T x‖ ∂μ) ≤ L * a ^ (4/5 - η - σ)) :
    Integrable (fun x => (a : ℂ) • T x) μ ∧
    (∫ x, ‖(a : ℂ) • T x‖ ∂μ) ≤ L * a ^ (9/5 - η - σ) := by
  refine ⟨hi.smul _, ?_⟩
  simp_rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  rw [show 9/5 - η - σ = 1 + (4/5 - η - σ) by ring, Real.rpow_add ha, Real.rpow_one]
  ring

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.historyBound
#print axioms XuGap.Sprint14.entryFromColumn
#print axioms XuGap.Sprint14.columnControl
#print axioms XuGap.Sprint14.rawSplit
#print axioms XuGap.Sprint14.rawLocal
