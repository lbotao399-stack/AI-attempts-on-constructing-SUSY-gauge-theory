import XuGap.MomentBudget
import XuGap.CommonWard

/-!
# A common initial test using ordinary dyadic intervals

The sector can vary arbitrarily along the input sequence to the
operator lift. The proof first extracts a single finite bandwidth,
then counts the unsuccessful tests in each sector using one and the
same square budget. Only the column at comparable energy and mass
requires the extra timelike estimate.
-/
noncomputable section
open Filter Real MeasureTheory Topology
namespace XuGap
variable {Λ : Type*} {μ : Λ → Measure (ℝ × Spatial)} {p q d : ℕ}
    {A b r C U : ℝ}

structure MomentData (μ : Λ → Measure (ℝ × Spatial)) (p q d : ℕ) (A r C U : ℝ) : Prop where
  loss : p = q+2+d
  strict : 0 < d
  radius : 0 < r
  coeff : 0 ≤ U
  transport : ∀ l, MassTransport (μ l) q A r
  coarse : ∀ l s, 0 < s → s ≤ r → (μ l).real (futureCap s) ≤ C*s^p
  rest : ∀ l, RestBudget (μ l) p U r

def startCount (A U : ℝ) (p d K : ℕ) :=
  ⌊((K:ℝ)^p*momentCost A U d) / (trialEnergy K)^2⌋₊

theorem MomentData.start (a : MomentData μ p q d A r C U) (hb : 0 < b)
    (B G : Λ → ℝ → ℝ) {F T R : ℝ} (hr : 0 < R)
    (bounds : ∀ l, TrialEstimates (B l) (G l) F T R)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun i => momentTest (μ (l i)) p r b K (j i)) atTop (𝓝 0)) →
      Tendsto (fun i => B (l i) (momentScale b (j i)) /
        momentScale b (j i)^5) atTop (𝓝 0)) :
    ∃ K J : ℕ, 0 < K ∧ K ≤ J ∧ momentScale b J ≤ R ∧
      ∀ l, B l (momentScale b (J+startCount A U p d K)/2) = 0 := by
  refine finite_start (momentScale_pos hb) (momentScale_anti hb) (momentScale_limit b)
    (f := fun K l j => momentTest (μ l) p r b K j)
    (fun _ _ _ => Real.sqrt_nonneg _) (fun l j => (a.transport l).test_mono hb p j)
    (fun K => (K:ℝ)^p*momentCost A U d) ?_ B G hr bounds lift
  intro K hk
  have he : Tendsto (fun J => 3*(K*momentScale b J)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using ((momentScale_limit b).const_mul (K:ℝ)).const_mul 3
  filter_upwards [he.eventually (gt_mem_nhds a.radius)] with J hJ
  exact fun l N => (a.transport l).test_budget a.loss a.strict hb
    (a.coarse l) a.coeff (a.rest l) hk (le_of_lt hJ) (N+1)

theorem MomentData.vanish (a : MomentData μ p q d A r C U) (hb : 0 < b)
    (B G : Λ → ℝ → ℝ) {F T R : ℝ} (hr : 0 < R)
    (bounds : ∀ l, TrialEstimates (B l) (G l) F T R)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun i => momentTest (μ (l i)) p r b K (j i)) atTop (𝓝 0)) →
      Tendsto (fun i => B (l i) (momentScale b (j i)) /
        momentScale b (j i)^5) atTop (𝓝 0)) :
    ∃ e : ℝ, 0 < e ∧ 2*e ≤ R ∧ ∀ l, B l (2*e) = 0 := by
  obtain ⟨K,J,_,_,hu,h⟩ := a.start hb B G hr bounds lift
  let N := startCount A U p d K
  have hp := momentScale_pos hb (J+N)
  have he := (momentScale_anti hb (Nat.le_add_right J N)).trans hu
  refine ⟨momentScale b (J+N)/4,by positivity,by linarith,fun l => ?_⟩
  rw [show 2*(momentScale b (J+N)/4) = momentScale b (J+N)/2 by ring]
  exact h l

#print axioms XuGap.MomentData.start
#print axioms XuGap.MomentData.vanish
end XuGap
