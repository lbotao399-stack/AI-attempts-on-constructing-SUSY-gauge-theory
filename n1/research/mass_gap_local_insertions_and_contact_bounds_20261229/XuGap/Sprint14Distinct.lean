import XuGap.Sprint14Registration
import XuGap.Sprint14RawPair
import XuGap.Sprint14RawNear

/-! U12, distinct physical bilinears. The measured Local and LocalRead
inequalities and the actual composed-column bound are analytic inputs.
No limits in the period, observation level or number of labels. -/
namespace XuGap.Sprint14

open MeasureTheory
noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Two physical rows per assignment. T and S retain the two local
columns at their original sites. The four covectors are the two
spin rows in exchange order and the two in direct order. -/
theorem distinctCentered [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hn : 0 < n) {a d C K η ε ρ : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hd : d = n*a) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (u v w z : Spin → ℂ) (T S : Spin × Spin → Site n → Site n → V)
    (hu : ∀ i, ‖u i‖ ≤ K * a ^ (-ε)) (hv : ∀ i, ‖v i‖ ≤ K * a ^ (-ε))
    (hw : ∀ i, ‖w i‖ ≤ K * a ^ (-ε)) (hz : ∀ i, ‖z i‖ ≤ K * a ^ (-ε))
    (ht : ∀ ij, Rows (fun x y => (a ^ (5 : ℝ)) • T ij x y) (C * a ^ (4/5 - η)))
    (hs : ∀ ij, Rows (fun x y => (a ^ (5 : ℝ)) • S ij x y) (C * a ^ (4/5 - η)))
    (R : ℕ) :
    let F := split a (spinPair u v T) (spinPair w z S)
    let b := boxConstant d (16*K^2*C) ρ * a ^ (4/5 - (η + 2*ε) - ρ)
    ‖inside F R‖ ≤ b ∧ ‖outside F R‖ ≤ b :=
  uniformSplit hn ha ha' hd hρ (by positivity) _ _
    (spinRows ha hC u v T hu hv ht) (spinRows ha hC w z S hw hz hs) R

/-- Convert the actual M = a₀/a factor before applying the mixed estimates. -/
theorem wardCost {a a₀ : ℝ} (ha : 0 < a) (h₀ : 0 < a₀) (L p : ℝ) :
    L * (a₀/a) ^ (6/5 : ℝ) * a ^ p =
      L * a₀ ^ (6/5 : ℝ) * a ^ (p - 6/5) := by
  rw [Real.div_rpow h₀.le ha.le, Real.rpow_sub ha]
  ring

/-- One permitted separated linear spectator, with the same truncation
as LocalRead. The arbitrary mask is implemented at a fixed raw site. -/
theorem distinctRawWard {H τ : Type*} [MeasurableSpace H] [Fintype τ]
    (μ : Measure H) (j : τ) (B : H → τ → Site n → ℂ)
    (T : Site n → (Site n → ℝ) → H → V) (m : Site n → Site n → ℝ)
    {a a₀ d K L ε η : ℝ} (ha : 0 < a) (h₀ : 0 < a₀) (hd : d = n*a) (hK : 0 ≤ K)
    (hm : ∀ y x, |m y x| ≤ 1)
    (hc : ∀ h y, (∑ k, ‖B h k y‖) ≤ K * a ^ (5/2 - ε))
    (hint : ∀ y w, (∀ x, |w x| ≤ 1) → Integrable (T y w) μ)
    (hL : ∀ y w, (∀ x, |w x| ≤ 1) →
      (∫ h, ‖T y w h‖ ∂μ) ≤ L * (a₀/a) ^ (6/5 : ℝ) * a ^ (9/5 - η))
    (hs : AEStronglyMeasurable (fun h => ∑ y, ((a : ℂ) * B h j y) • T y (m y) h) μ) :
    let S := fun h => ∑ y, ((a : ℂ) * B h j y) • T y (m y) h
    Integrable S μ ∧
    (∫ h, ‖S h‖ ∂μ) ≤ d^4 * K * (L * a₀ ^ (6/5 : ℝ)) * a ^ (1/10 - ε - η) := by
  simp_rw [wardCost ha h₀] at hL
  have b := rawSplit μ j B T m ha hd hK hm hc hint hL hs
  rw [show 13/10 - ε - η - 6/5 = 1/10 - ε - η by ring] at b
  exact b

theorem localRawWard {H : Type*} [MeasurableSpace H] (μ : Measure H)
    (T : H → V) {a a₀ L η : ℝ} (ha : 0 < a) (h₀ : 0 < a₀)
    (hi : Integrable T μ)
    (h : (∫ x, ‖T x‖ ∂μ) ≤ L * (a₀/a) ^ (6/5 : ℝ) * a ^ (4/5 - η)) :
    Integrable (fun x => (a : ℂ) • T x) μ ∧
    (∫ x, ‖(a : ℂ) • T x‖ ∂μ) ≤ (L * a₀ ^ (6/5 : ℝ)) * a ^ (3/5 - η) := by
  rw [wardCost ha h₀] at h
  have b := rawLocal μ T ha hi h
  rw [show 9/5 - η - 6/5 = 3/5 - η by ring] at b
  exact b

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.distinctCentered
#print axioms XuGap.Sprint14.wardCost
#print axioms XuGap.Sprint14.distinctRawWard
#print axioms XuGap.Sprint14.localRawWard
