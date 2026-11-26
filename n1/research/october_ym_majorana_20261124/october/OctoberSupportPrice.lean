-- SPDX-License-Identifier: Apache-2.0
import OctoberDominatedSlots
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Meadow.Loft

set_option autoImplicit false
noncomputable section
namespace YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
open Function Filter Finset Lattice RG Wilson Pressure Push Push.AbsoluteSums
open AnalyticBridge VerifiedReset Collection Quotes Song RG.Shoot
open scoped Topology BigOperators Classical

/-- The input already paid p.supportExponent. Only the extra three units
of the early exponent must be bought on the actual support. -/
theorem transfer_price {G : Gauge} {c : Side} (X : BudgetPoint) (P : Listing G c)
    {d r : ℕ → ℝ} {M z : ℝ} (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 ≤ r i) (hM : 0 ≤ M)
    (hc : ∀ i, r i * Real.exp (3 * (coverNumber X.B (P.reg i).support : ℝ)) ≤ M)
    (h : SumBudget (fun i => X.mass (P.reg i).support (d i)) z) :
    early X P.reg (fun i => r i * d i) (M*z) := by
  intro o
  apply budget_mono (budget_scale hM h)
  · intro i
    split
    · exact mul_nonneg (mul_nonneg (hr i) (hd i)) (Real.exp_pos _).le
    · exact le_rfl
  · intro i
    split
    · dsimp only
      unfold preExponent BudgetPoint.mass
      rw [add_mul, Real.exp_add]
      have hp := mul_le_mul_of_nonneg_right (hc i)
        (mul_nonneg (Real.exp_pos (X.supportExponent * coverNumber X.B (P.reg i).support)).le (hd i))
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hp
    · exact mul_nonneg hM (h.1 i)

/-- A single occupied regular address detects the full operator bound. -/
theorem transfer_price_iff {G : Gauge} {c : Side} (X : BudgetPoint) (P : Listing G c)
    {r : ℕ → ℝ} {M : ℝ} (hr : ∀ i, 0 ≤ r i) (hM : 0 ≤ M) :
    (∀ i, r i * Real.exp (3 * (coverNumber X.B (P.reg i).support : ℝ)) ≤ M) ↔
    (∀ (d : ℕ → ℝ) (z : ℝ), (∀ i, 0 ≤ d i) →
      SumBudget (fun i => X.mass (P.reg i).support (d i)) z →
      early X P.reg (fun i => r i * d i) (M*z)) := by
  constructor
  · intro cap d z hd h
    exact transfer_price X P hd hr hM cap h
  · intro all i
    let d (j : ℕ) : ℝ := if j = i then 1 else 0
    let z := Real.exp (X.supportExponent * (coverNumber X.B (P.reg i).support : ℝ))
    have hd j : 0 ≤ d j := by by_cases hj : j = i <;> simp [d,hj]
    have hone : HasSum (fun j => X.mass (P.reg j).support (d j)) z := by
      apply (hasSum_ite_eq i z).congr_fun
      intro j
      by_cases hj : j = i
      · subst j; simp [d,z,BudgetPoint.mass]
      · simp [d,hj,BudgetPoint.mass]
    have h := budget_single (all d z hd
      ⟨fun j => mul_nonneg (Real.exp_pos _).le (hd j), hone.summable, hone.tsum_eq.le⟩ (P.reg i).site) i
    have hz : 0 < z := Real.exp_pos _
    apply (le_of_mul_le_mul_right ?_ hz : r i * Real.exp (3 * (coverNumber X.B (P.reg i).support : ℝ)) ≤ M)
    simpa only [if_true, d, mul_one, preExponent, add_mul, Real.exp_add, z,
      mul_comm, mul_left_comm, mul_assoc] using h

/-- Nonwrapping is not required; every listed support lies in the full torus. -/
theorem cover_le_full {c : Side} (B : ℕ) (S : Support c) :
    coverNumber B S ≤ coverNumber B (univ : Support c) := by
  obtain ⟨D, h, hcard⟩ := coverNumber_realized B (univ : Support c)
  exact (Corona.list_cost B (X:=S) (D:=D) ⟨(subset_univ S).trans h.1, h.2⟩).trans_eq hcard

variable {G : Gauge} {c : Side} {P : Listing G c} {X : BudgetPoint}
    {u : ℝ → Source G c} {s : Set ℝ}

/-- A weighted pointwise attenuation at x extends to every y in its actual
deviation ball. The radius depends only on the multiplier and the cover cost. -/
theorem at_deviation {x : ℝ} {f : ℕ → ℝ} (hs : Summable f)
    (hf : ∀ i, X.supBounds (P.reg i).site (P.reg i).support ((u x).logRead i) (f i))
    (r : ℕ → ℕ → ℝ) (hr : ∀ m i, 0 ≤ r m i ∧ r m i ≤ 1)
    (h0 : ∀ i, Tendsto (fun m => r m i) atTop (𝓝 0))
    {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (cap : ∀ m i, r m i * Real.exp (3*(coverNumber X.B (P.reg i).support : ℝ)) ≤ M) :
    ∀ᶠ m in atTop, ∀ y : ℝ,
      deviation X (P.read (u x)) (P.read (u y)) (a/(2*M)) →
      ∃ w : ℕ → ℝ, early X P.reg w a ∧
        ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ r m i) → ∀ i,
          X.supBounds (P.reg i).site (P.reg i).support (b i • (u y).logRead i) (w i) := by
  have base := dominated_slots X P (u x).logRead f (fun _ => 1) hf
    (fun _ => zero_le_one) (by simpa only [one_mul] using hs) r hr h0 (half_pos ha)
  filter_upwards [base] with m hbase y hdev
  obtain ⟨d, _, hd, _, hcost, _⟩ := hdev
  have hvar := transfer_price X P (fun i => (hd i).1) (fun i => (hr m i).1)
    hM.le (cap m) hcost
  refine ⟨fun i => r m i*f i + r m i*d i, ?_, ?_⟩
  · intro o
    have h := budget_plus (hbase.1 o) (hvar o)
    rw [show a/2+M*(a/(2*M))=a by field_simp; ring] at h
    convert h using 2 with i
    dsimp only
    split <;> ring
  · intro b hb i
    have hplain : X.supBounds (P.reg i).site (P.reg i).support ((u y).logRead i) (f i + d i) := by
      refine ⟨add_nonneg (hf i).1 (hd i).1, ?_⟩
      intro U hU l hl hdir
      have htri (v w : ℝ) : ‖w‖ ≤ ‖v‖ + ‖v-w‖ := by
        nth_rw 1 [← sub_sub_cancel v w]
        exact norm_sub_le ..
      exact (htri _ _).trans (add_le_add ((hf i).2 U hU l hl hdir) ((hd i).2 U hU l hl hdir))
    apply CouplingShape.sup_larger (CouplingShape.sup_scale (b i) hplain)
    dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (hb i) hplain.1

/-- Recover the October neighborhood theorem with the cover surcharge in
place of the old volume estimate. The original conclusion is unchanged. -/
theorem exceeded (X : BudgetPoint) (A : ℕ → ℕ → Prop)
    {h : ℝ → Collection.Source G c} {T : Set ℝ} (hv : Compared P X h T)
    (hp : ∀ x ∈ T, ∀ i, X.Regular (P.reg i).support ((h x).logRead i))
    {x : ℝ} (hX : x ∈ T) (hy : ∃ f : ℕ → ℝ, Summable f ∧ ∀ i,
      X.supBounds (P.reg i).site (P.reg i).support ((h x).logRead i) (f i))
    (hm : ∀ i, ∀ᶠ k in atTop, ¬ A k i) (t : ℝ) (ht : 0 < t) :
    ∃ Z ∈ 𝓝[T] x, ∀ᶠ k in atTop, ∀ y ∈ Z,
      Meadow.Budget X P.reg (fun i => if A k i then (h y).logRead i else 0) t := by
  obtain ⟨f, hs, hf⟩ := hy
  let M := Real.exp (3*(coverNumber X.B (univ : Support c) : ℝ))
  have hM : 0 < M := Real.exp_pos _
  let r (m i : ℕ) : ℝ := if A m i then 1 else 0
  have hr (m i) : 0 ≤ r m i ∧ r m i ≤ 1 := by by_cases h : A m i <;> simp [r,h]
  have h0 i : Tendsto (fun m => r m i) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((hm i).mono fun m hm => (if_neg hm).symm)
  have cap m i : r m i * Real.exp (3*(coverNumber X.B (P.reg i).support : ℝ)) ≤ M := by
    apply (mul_le_of_le_one_left (Real.exp_pos _).le (hr m i).2).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cover_le_full ..)) (by norm_num)
  have H := at_deviation (P:=P) (u:=h) hs hf r hr h0 hM ht cap
  have hz := hv.deviation_at hX (div_pos ht (mul_pos (by norm_num : (0:ℝ)<2) hM))
  refine ⟨{y | y ∈ T ∧ deviation X (P.read (h x)) (P.read (h y)) (t/(2*M))},
    inter_mem self_mem_nhdsWithin hz, ?_⟩
  filter_upwards [H] with m Hm y hy
  obtain ⟨w, hw, hb⟩ := Hm y hy.2
  refine ⟨w, hw, ?_⟩
  intro i
  have bound := hb (r m) (fun j => (abs_of_nonneg (hr m j).1).le) i
  have reg := CouplingShape.reg_scale (r m i) (hp y hy.1 i)
  by_cases hi : A m i <;> simpa only [r,hi,if_true,if_false,one_smul,zero_smul] using And.intro reg bound

example : @exceeded = @Meadow.exceeded := rfl
end YM.PhysicalNext.Repeat.Meadow.OctoberRecovery
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.transfer_price
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.transfer_price_iff
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.cover_le_full
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.at_deviation
#print axioms YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.exceeded
