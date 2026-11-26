-- SPDX-License-Identifier: Apache-2.0
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Meadow.Loft

/-! A single cutoff on a compact parameter set controls every signed contraction
of the tail. For each parameter, one and the same regular-address majorant
controls all these contractions. -/
set_option autoImplicit false
noncomputable section
namespace YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
open Function Filter Lattice RG Pressure Tree Wilson Finset Matrix
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Animals
open Further.PhysicalPeriodLimitF933 Macrame Bloch Laurent Shell Census Raw Footprint Matter Deck Mint Greenbelt
open Poll Pond MeasureTheory ProbabilityTheory Stellar Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open scoped Topology BigOperators Classical Matrix.Norms.Frobenius ContDiff Interval InnerProductSpace
variable {G : Gauge} {c : Side} {s : Set ℝ} {H Z : Listing G c} {u : ℝ → Collection.Source G c}

theorem uniform_weighted_tail (hf : ∀ i, (Z.reg i).support = (H.reg i).support)
    (p : BudgetPoint) (h : IsCompact s) (hm : Compared H p u s)
    (hu : ∀ x ∈ s, ∃ w T, Collection.Local Z p (u x) w T) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℕ, ∀ x ∈ s, ∃ w : ℕ → ℝ, Quotes.early p H.reg w a ∧
      ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) → (∀ i < K, b i = 0) → ∀ i,
        p.Regular (H.reg i).support (b i • (u x).logRead i) ∧
        p.supBounds (H.reg i).site (H.reg i).support (b i • (u x).logRead i) (w i) := by
  have hy x (hx : x ∈ s) i : p.Regular (H.reg i).support ((u x).logRead i) := by
    rw [← hf]
    obtain ⟨w, T, h'⟩ := hu x hx
    exact h'.smooth i
  have hEventually (i : ℕ) : ∀ᶠ k in atTop, ¬ k ≤ i :=
    (eventually_gt_atTop i).mono fun _ hki => not_le.mpr hki
  have tail : ∀ᶠ k in atTop, ∀ x ∈ s,
      Meadow.Budget p H.reg (fun i => if k ≤ i then (u x).logRead i else 0) a := by
    apply Meadow.night _ h
    intro x hx
    obtain ⟨w, T, hB⟩ := hu x hx
    obtain ⟨v, hv, hvTail⟩ :=
      Meadow.exceeded p (fun k i => k ≤ i) hm hy hx (Meadow.furlough p hf hB) hEventually a ha
    refine ⟨v, hv, ?_⟩
    filter_upwards [hvTail] with k hk y hy
    have eqMask :
        (fun i => @ite (Config G c → ℝ) (k ≤ i) (Classical.propDecidable _) ((u y).logRead i) 0) =
          (fun i => if k ≤ i then (u y).logRead i else 0) := by
      funext i
      by_cases hi : k ≤ i <;> simp only [hi, if_true, if_false]
    exact eqMask ▸ hk y hy
  obtain ⟨K, hK⟩ := tail.exists
  refine ⟨K, ?_⟩
  intro x hx
  obtain ⟨w, hw, hreg⟩ := hK x hx
  refine ⟨w, hw, ?_⟩
  intro b hb hz i
  obtain ⟨hr, hs⟩ := hreg i
  have hfield : b i • (if K ≤ i then (u x).logRead i else 0) = b i • (u x).logRead i := by
    by_cases hi : K ≤ i
    · rw [if_pos hi]
    · simp [hi, hz i (lt_of_not_ge hi)]
  rw [← hfield]
  refine ⟨CouplingShape.reg_scale (b i) hr, CouplingShape.sup_larger (CouplingShape.sup_scale (b i) hs) ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb i) hs.1

/-- The original variable-mask conclusion follows by removing the finite
prefix simultaneously, then taking the zero-one multiplier for each mask. -/
theorem cashier (hf : ∀ i, (Z.reg i).support = (H.reg i).support) (p : BudgetPoint)
    (P : ℕ → ℕ → Prop) (h : IsCompact s) (he : ∀ i, ∀ᶠ k in atTop, ¬ P k i)
    (hm : Compared H p u s) (hu : ∀ x ∈ s, ∃ w T, Collection.Local Z p (u x) w T)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ k in atTop, ∀ x ∈ s, Meadow.Budget p H.reg (fun i => if P k i then (u x).logRead i else 0) a := by
  obtain ⟨K, hK⟩ := uniform_weighted_tail hf p h hm hu a ha
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr (fun i _ => he i)] with k hk x hx
  obtain ⟨w, hw, hmul⟩ := hK x hx
  refine ⟨w, hw, ?_⟩
  let b (i : ℕ) : ℝ := if P k i then 1 else 0
  have hb (i : ℕ) : |b i| ≤ 1 := by by_cases hi : P k i <;> simp [b, hi]
  have hz (i : ℕ) (hi : i < K) : b i = 0 := if_neg (hk i (Finset.mem_range.mpr hi))
  intro i
  have hfield := hmul b hb hz i
  by_cases hi : P k i <;> simpa only [b, hi, if_true, if_false, one_smul, zero_smul] using hfield

example : @cashier = @Meadow.cashier := rfl

end YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.uniform_weighted_tail
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.cashier
#print axioms YM.PhysicalNext.Repeat.Meadow.cashier
