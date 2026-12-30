import ActualCompactRPLimit

/-! The literal forward-field read/plane-shift comparison in the reviewed
Step05 bridge adds an o_N(1) term at each fixed observing level t. There
is no required exponential rate. The existing comparison tolerances absorb
it by increasing C by one, without taking t=N or a diagonal cutoff. -/
noncomputable section
open Filter
open scoped Topology ComplexOrder Matrix
namespace Step18Prep

theorem comparisonAbsorbVanishing {I : Type*} [Fintype I]
    (K : ℕ → Matrix I I ℂ) (A M : ℕ → ℝ) (C : ℝ)
    (h0 : 1 ≤ M 0) (hgrow : ∀ j, 3 * M j ≤ M (j+1))
    (E : ℕ → ℕ → ℝ)
    (hE : ∀ᶠ t in atTop, Tendsto (E t) atTop (𝓝 0))
    (hcmp : ∀ᶠ t in atTop, ∀ᶠ j in atTop, ∃ B : Matrix I I ℂ,
      B.PosSemidef ∧ ∀ i l,
      ‖B i l - K j i l‖ ≤
        A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ)) + E t j) :
    ∀ᶠ t in atTop, ∀ᶠ j in atTop, ∃ B : Matrix I I ℂ,
      B.PosSemidef ∧ ∀ i l,
      ‖B i l - K j i l‖ ≤
        A t * (1/2:ℝ)^(j-t) + (C+1) * (M (t-1))^(-(1/20:ℝ)) := by
  have hM : ∀ j, 1 ≤ M j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => linarith [hgrow j]
  filter_upwards [hE,hcmp] with t ht hc
  let δ : ℝ := (M (t-1))^(-(1/20:ℝ))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by linarith [hM (t-1)]) _
  have herr : ∀ᶠ j in atTop, E t j < δ := ht.eventually (gt_mem_nhds hδ)
  filter_upwards [hc,herr] with j ⟨B,hB,hineq⟩ he
  refine ⟨B,hB,fun i l => ?_⟩
  change ‖B i l - K j i l‖ ≤ A t * (1/2:ℝ)^(j-t) + (C+1)*δ
  have h := hineq i l
  change ‖B i l - K j i l‖ ≤ A t * (1/2:ℝ)^(j-t) + C * δ + E t j at h
  nlinarith

#print axioms comparisonAbsorbVanishing
end Step18Prep
