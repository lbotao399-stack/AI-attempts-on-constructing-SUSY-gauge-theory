import XuGap.Sprint14Raw

/-! Paired gives a better small-box bound in the mixed case. There is
one fine column per raw component, and one local row with its original
a^(5/2) normalization. No additional linear spectator is used here. -/
namespace XuGap.Sprint14

open MeasureTheory
noncomputable section

variable {H V τ : Type*} [MeasurableSpace H] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [Fintype τ] {n : ℕ}

def mixedBox (a : ℝ) (R : ℕ) (j : τ) (B : H → τ → Site n → ℂ)
    (T : Site n → Site n → H → V) (h : H) :=
  ∑ y, (((a ^ (7/2 : ℝ) : ℝ) : ℂ) * B h j y) • ∑ x ∈ neighbors R y, T y x h

/-- The two-site count uses the raw site as the outer index. No
absolute expansion of the second site is used in rawSplit itself. -/
theorem mixedNear (μ : Measure H) (j : τ) (B : H → τ → Site n → ℂ)
    (T : Site n → Site n → H → V) {a d K P ε η δ : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hd : d = n*a) (hδ : δ ≤ 1/4)
    (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hc : ∀ h y, (∑ i, ‖B h i y‖) ≤ K * a ^ (5/2 - ε))
    (hi : ∀ y x, Integrable (T y x) μ)
    (hp : ∀ y x, (∫ h, ‖T y x h‖ ∂μ) ≤ P * a ^ (-η))
    (hs : AEStronglyMeasurable (mixedBox a (radius a δ) j B T) μ) :
    Integrable (mixedBox a (radius a δ) j B T) μ ∧
    (∫ h, ‖mixedBox a (radius a δ) j B T h‖ ∂μ) ≤
      81*d^4*K*P * a ^ (1+4*δ - ε - η) := by
  let R := radius a δ
  let A (y : Site n) (h : H) := ∑ x ∈ neighbors R y, T y x h
  have iA (y) : Integrable (A y) μ := integrable_finset_sum _ fun x _ => hi y x
  have cost (y) : (∫ h, ‖A y h‖ ∂μ) ≤ (81 * a ^ (4*δ-1)) * (P * a ^ (-η)) := by
    have iN (x) (_ : x ∈ neighbors R y) : Integrable (fun h => ‖T y x h‖) μ :=
      (hi y x).norm
    refine (integral_mono (iA y).norm (integrable_finset_sum _ iN)
      (fun h => norm_sum_le _ _)).trans ?_
    rw [integral_finset_sum _ iN]
    refine (Finset.sum_le_sum (fun x _ => hp y x)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (by exact_mod_cast neighborCount R y) (radiusCost ha ha' hδ)
  have bound := historyBound μ A _ hs (b := a ^ (7/2 : ℝ) * (K * a ^ (5/2 - ε)))
    (by positivity) iA cost (by
      intro h
      unfold mixedBox
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro y _
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (entryFromColumn (B h) (hc h) j y) (by positivity))
        (norm_nonneg _))
  refine ⟨bound.1, bound.2.trans_eq ?_⟩
  rw [physicalCount ha hd, show 1+4*δ - ε - η =
    (-4 : ℝ) + 7/2 + (5/2 - ε) + (4*δ - 1) + -η by ring,
    Real.rpow_add ha, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_add ha]
  ring

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.mixedNear
