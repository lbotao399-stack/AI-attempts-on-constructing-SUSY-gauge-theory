-- SPDX-License-Identifier: Apache-2.0
import OctoberDominatedSlots
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Meadow.Loft

set_option autoImplicit false
noncomputable section
namespace YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
open Function Filter Lattice RG Wilson Pressure Push Push.AbsoluteSums
open AnalyticBridge VerifiedReset Collection Quotes Song RG.Shoot
open scoped Topology BigOperators Classical

variable {G : Gauge} {c : Side} {P Z : Listing G c} {X : BudgetPoint}
    {u : ℝ → Source G c} {s : Set ℝ}

/-- Pointwise convergence of bounded scalar multipliers at each address is
enough, even if no address ever disappears. One price works for all permitted
multipliers at a given parameter and truncation. -/
theorem compact_attenuation (hf : ∀ i, (Z.reg i).support = (P.reg i).support)
    (hs : IsCompact s) (hc : Compared P X u s)
    (hlocal : ∀ x ∈ s, ∃ w T, Collection.Local Z X (u x) w T)
    (r : ℕ → ℕ → ℝ) (hr : ∀ m i, 0 ≤ r m i ∧ r m i ≤ 1)
    (h0 : ∀ i, Tendsto (fun m => r m i) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ y ∈ s, ∃ w : ℕ → ℝ, early X P.reg w a ∧
      ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ r m i) → ∀ i,
        X.Regular (P.reg i).support (b i • (u y).logRead i) ∧
        X.supBounds (P.reg i).site (P.reg i).support (b i • (u y).logRead i) (w i) := by
  -- Close the assertion over the compact set by means of relative neighborhoods.
  apply Meadow.night (fun m y => ∃ w : ℕ → ℝ, early X P.reg w a ∧
    ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ r m i) → ∀ i,
      X.Regular (P.reg i).support (b i • (u y).logRead i) ∧
      X.supBounds (P.reg i).site (P.reg i).support (b i • (u y).logRead i) (w i)) hs
  intro x hx
  obtain ⟨_, _, hloc⟩ := hlocal x hx
  obtain ⟨f, hsum, hbound⟩ := Meadow.furlough X hf hloc
  have htail := dominated_slots X P (u x).logRead f (fun _ => 1) hbound
    (fun _ => zero_le_one) (by simpa only [one_mul] using hsum) r hr h0 (half_pos ha)
  obtain ⟨B, hB, charge⟩ := Yearling.bounty c (headline X)
  let z := a / (2 * B)
  have hz : 0 < z := div_pos ha (mul_pos (by norm_num) (zero_lt_one.trans_le hB))
  let Y := {y | y ∈ s ∧ deviation X (P.read (u x)) (P.read (u y)) z}
  refine ⟨Y, inter_mem self_mem_nhdsWithin (hc.deviation_at hx hz), ?_⟩
  filter_upwards [htail] with m hm y hy
  obtain ⟨hys, d, _, hd, _, hdCost, _⟩ := hy
  have hcharge := charge _ (fun i => (P.reg i).support) _ z
    (BetaTransport.budget_unweighted (fun i => (hd i).1) hdCost)
  refine ⟨fun i => r m i * f i + d i, ?_, ?_⟩
  · intro o
    let g i := if (P.reg i).site = o then
      d i * Real.exp (preExponent X * coverNumber X.B (P.reg i).support) else 0
    have hg : SumBudget g (a / 2) := by
      apply budget_loosen (budget_mono hcharge _ _) _
      · intro i
        unfold g
        split
        · exact mul_nonneg (hd i).1 (Real.exp_nonneg _)
        · exact le_rfl
      · intro i
        unfold g
        split
        · exact le_of_eq (mul_comm ..)
        · exact hcharge.1 i
      · unfold z
        apply le_of_eq
        field_simp
    have h := budget_plus (hm.1 o) hg
    rw [add_halves] at h
    convert h using 2 with i
    unfold g
    dsimp only
    split <;> ring
  · intro b hb i
    obtain ⟨_, _, hl⟩ := hlocal y hys
    have hreg : X.Regular (P.reg i).support ((u y).logRead i) := hf i ▸ hl.smooth i
    refine ⟨CouplingShape.reg_scale (b i) hreg, ?_⟩
    have hplain : X.supBounds (P.reg i).site (P.reg i).support ((u y).logRead i) (f i + d i) := by
      refine ⟨add_nonneg (hbound i).1 (hd i).1, ?_⟩
      intro U hU l hl hdirections
      have triangle (v w : ℝ) : ‖w‖ ≤ ‖v‖ + ‖v-w‖ := by
        nth_rw 1 [← sub_sub_cancel v w]
        exact norm_sub_le ..
      exact (triangle _ _).trans (add_le_add ((hbound i).2 U hU l hl hdirections)
        ((hd i).2 U hU l hl hdirections))
    apply CouplingShape.sup_larger (CouplingShape.sup_scale (b i) hplain)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hb i) (hbound i).1)
      (mul_le_of_le_one_left (hd i).1 ((hb i).trans (hr m i).2))

end YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.compact_attenuation
