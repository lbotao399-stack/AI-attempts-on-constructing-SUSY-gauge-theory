-- SPDX-License-Identifier: Apache-2.0
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Meadow.Blox

set_option autoImplicit false
noncomputable section
namespace YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
open Function Filter Lattice RG Wilson Pressure Push Push.AbsoluteSums
open AnalyticBridge VerifiedReset Collection Quotes Song RG.Shoot
open scoped Topology BigOperators Classical

/-- The price is selected before the signed multipliers. Its dominating
sequence can grow with the address if its product with the source is summable. -/
theorem dominated_slots {G : Gauge} {c : Side} (X : BudgetPoint) (P : Listing G c)
    (v : ℕ → Config G c → ℝ) (f D : ℕ → ℝ)
    (hf : ∀ i, X.supBounds (P.reg i).site (P.reg i).support (v i) (f i))
    (hD : ∀ i, 0 ≤ D i) (hDf : Summable (fun i => D i * f i))
    (r : ℕ → ℕ → ℝ) (hr : ∀ m i, 0 ≤ r m i ∧ r m i ≤ D i)
    (h0 : ∀ i, Tendsto (fun m => r m i) atTop (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ m in atTop, early X P.reg (fun i => r m i * f i) k ∧
      ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ r m i) → ∀ i,
        X.supBounds (P.reg i).site (P.reg i).support (b i • v i) (r m i * f i) := by
  let E (i : ℕ) := Real.exp (preExponent X * coverNumber X.B (P.reg i).support)
  have hE i : 0 ≤ E i := (Real.exp_pos _).le
  have hn i : 0 ≤ D i * f i := mul_nonneg (hD i) (hf i).1
  have hs : Summable (fun i => (D i * f i) * E i) := by
    have h := BetaTransport.summable_mass (headline X) (fun i => (P.reg i).support) hn hDf
    simpa only [BudgetPoint.mass, headline, E, mul_comm (D _ * f _)] using h
  let g (m i : ℕ) := (r m i * f i) * E i
  have hp m i : 0 ≤ g m i := mul_nonneg (mul_nonneg (hr m i).1 (hf i).1) (hE i)
  have hle m i : g m i ≤ D i * f i * E i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr m i).2 (hf i).1) (hE i)
  have hlim i : Tendsto (fun m => g m i) atTop (𝓝 0) := by
    simpa only [zero_mul] using (((h0 i).mul_const (f i)).mul_const (E i))
  have hl : Tendsto (fun m => ∑' i, g m i) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence hs hlim
      (Eventually.of_forall (fun m i => (Real.norm_of_nonneg (hp m i)).trans_le (hle m i)))
    simpa only [tsum_zero] using h
  filter_upwards [hl.eventually_le_const hk] with m hm
  constructor
  · intro o
    apply budget_mono (f := g m) ⟨hp m, hs.of_nonneg_of_le (hp m) (hle m), hm⟩
    · intro i
      split
      · exact hp m i
      · exact le_rfl
    · intro i
      split
      · exact le_rfl
      · exact hp m i
  · intro b hb i
    exact CouplingShape.sup_larger (CouplingShape.sup_scale (b i) (hf i))
      (mul_le_mul_of_nonneg_right (hb i) (hf i).1)

/-- The original fixed-parameter mask is a zero-one specialization. -/
theorem limits {G : Gauge} {c : Side} {P : Listing G c} (X : BudgetPoint) (A : ℕ → ℕ → Prop)
    {h : ℝ → Collection.Source G c} {k : ℝ} (a : ℝ)
    (ha : ∃ f : ℕ → ℝ, Summable f ∧ ∀ i,
      X.supBounds (P.reg i).site (P.reg i).support ((h a).logRead i) (f i))
    (he : ∀ i, ∀ᶠ m in atTop, ¬ A m i) (hk : 0 < k) :
    ∀ᶠ m in atTop, ∃ f : ℕ → ℝ, (∀ i, X.supBounds (P.reg i).site (P.reg i).support
      (if A m i then (h a).logRead i else 0) (f i)) ∧ early X P.reg f k := by
  obtain ⟨f, hs, hf⟩ := ha
  let r (m i : ℕ) : ℝ := if A m i then 1 else 0
  have hr (m i) : 0 ≤ r m i ∧ r m i ≤ 1 := by by_cases h : A m i <;> simp [r,h]
  have h0 i : Tendsto (fun m => r m i) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((he i).mono fun m hm => (if_neg hm).symm)
  have H := dominated_slots X P (h a).logRead f (fun _ => 1) hf (fun _ => zero_le_one)
    (by simpa only [one_mul] using hs) r hr h0 hk
  filter_upwards [H] with m hm
  refine ⟨_, ?_, hm.1⟩
  intro i
  have bound := hm.2 (r m) (fun j => (abs_of_nonneg (hr m j).1).le) i
  by_cases hi : A m i <;> simpa only [r,hi,if_true,if_false,one_smul,zero_smul] using bound

example : @limits = @Meadow.limits := rfl
end YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.dominated_slots
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.limits
