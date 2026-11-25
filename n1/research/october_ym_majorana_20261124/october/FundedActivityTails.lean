-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.ConstructionRun

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.RG YM.AnalyticBridge.VerifiedReset
open YM.PhysicalNext.Repeat YM.Extra.Iteration
open YM.Next.Scheduling YM.Progress.DirectedRecipe.Payments
open scoped BigOperators Classical

private theorem tail_of_weighted {a c : ℝ} (ha : 0 ≤ a) (d : ℕ)
    (belongs : ℕ → Prop) [DecidablePred belongs] (size : ℕ → ℕ) (k v : ℕ → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hv : ∀ i, 0 ≤ v i)
    (bound : ∀ i, belongs i → d ≤ size i → v i ≤ k i)
    (weighted : SumBudget (fun i => if belongs i then k i * Real.exp (a*size i) else 0) c) :
    SumBudget (fun i => if belongs i ∧ d ≤ size i then v i else 0)
      (Real.exp (-(a*d))*c) := by
  apply Cost.mono (Cost.scale weighted (Real.exp (-(a*d))) (Real.exp_pos _).le)
  · intro i; split <;> first | exact hv i | exact le_rfl
  intro i
  by_cases picked : belongs i ∧ d ≤ size i
  · simp only [if_pos picked, if_pos picked.1]
    have h1 : 1 ≤ Real.exp (a*size i + -(a*d)) := Real.one_le_exp (by
      have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr picked.2 : (d:ℝ) ≤ size i) ha
      linarith)
    calc
      v i ≤ k i := bound i picked.1 picked.2
      _ ≤ k i * Real.exp (a*size i + -(a*d)) := le_mul_of_one_le_right (hk i) h1
      _ = _ := by rw [Real.exp_add]; ring
  · rw [if_neg picked]
    exact mul_nonneg (Real.exp_pos _).le (weighted.1 i)

/-- Absolute tails at one coarse site, in the regular derivative norm and in
the large-field coefficient norm. Each index may use its own field and directions. -/
structure ActivityTails {G : YM.Gauge} {n : Side} (X : Collection.Listing G n)
    (v : Collection.Source G n) (p : BudgetPoint) (E K : ℝ) : Prop where
  regular (o : Site n) (d : ℕ) (U : ℕ → Config G n) (l : ℕ → List (Directions G n))
      (tests : ∀ i, (X.reg i).site = o → d ≤ coverNumber p.B (X.reg i).support →
        Healthy p.threshold (X.reg i).support (U i) ∧ (l i).length ≤ p.order ∧
          ∀ A ∈ l i, p.dirBound (X.reg i).site A) :
    SumBudget (fun i => if (X.reg i).site = o ∧ d ≤ coverNumber p.B (X.reg i).support then
      ‖leftDerivs (v.logRead i) (l i) (U i)‖ else 0)
      (Real.exp (-((p.supportExponent+3)*d))*E)
  forced (o : Site n) (d : ℕ) (U : ℕ → Config G n) :
    SumBudget (fun i => if o ∈ (X.hard i).support ∧ d ≤ coverNumber p.B (X.hard i).support
      then ‖v.hardRead i (U i)‖ else 0) (Real.exp (-((p.supportExponent+1)*d))*K)

private theorem local_activity_tails {G : YM.Gauge} {n : Side} {X : Collection.Listing G n}
    {v : Collection.Source G n} {p : BudgetPoint} {E K : ℝ}
    (localData : Collection.Local X p v E K) : ActivityTails X v p E K := by
  constructor
  · intro o d U l tests
    obtain ⟨u,hu,book⟩ := localData.cheap
    apply tail_of_weighted (a := p.supportExponent+3) (by linarith [p.exponent_pos])
      d (fun i => (X.reg i).site = o) (fun i => coverNumber p.B (X.reg i).support)
      u _ (fun i => (hu i).1) (fun _ => norm_nonneg _) _ (book o)
    intro i ho hc
    obtain ⟨healthy,length,directions⟩ := tests i ho hc
    exact (hu i).2 _ healthy _ length directions
  · intro o d U
    obtain ⟨k,hk,book⟩ := localData.expensive
    exact tail_of_weighted (a := p.supportExponent+1) (by linarith [p.exponent_pos])
      d (fun i => o ∈ (X.hard i).support) (fun i => coverNumber p.B (X.hard i).support)
      k _ (fun i => (hk i).1) (fun _ => norm_nonneg _)
      (fun i _ _ => (hk i).2 (U i)) (book o)

/-- The exact ratio of the two gauge scales retains one half of the Gaussian
monitor exponent throughout the original coupling band. -/
theorem strong_budget_on_band {F : Postage} (P : Pairing F) {y β : ℝ}
    (hy : 0 < y) (lower : y/2 ≤ β) :
    P.strong y β ≤ P.C * Real.exp (-(P.r/2) * (Instrument.plain.P y)^2) := by
  have hβ : 0 < β := (half_pos hy).trans_le lower
  have ratio : (Instrument.plain.t y / Clock.gap β)^2 =
      (β/y)*(Instrument.plain.P y)^2 := by
    unfold Instrument.t Clock.gap
    rw [div_inv_eq_mul, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hβ.le]
    ring
  have hr : 0 ≤ P.r := (F.pos.trans P.after_L).le
  have half : 1/2 ≤ β/y := (le_div_iff₀ hy).mpr (by linarith)
  unfold Pairing.strong
  rw [ratio]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) P.C_nonneg
  have mono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left half hr) (sq_nonneg (Instrument.plain.P y))
  linarith only [mono]

/-- Extract the supplier actually retained by the funded nonlinear step.
Both input and output are the selected physical representatives, at every N,m,p. -/
theorem funded_activity_tails {G : YM.Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b)
    (N m p : ℕ) (hm : m < N) :
    let R := YM.Independent.fundedRun g hb
    ∃ l t Q, ∃ H : Mallow.Spring R.kit N m p l t Q, ∃ x ∈ Set.Icc l t,
      R.family.path.rep N p (m+1) = Q x ∧ R.family.path.rep N p m = H.result x ∧
      ActivityTails H.X' (H.V' x) (R.alloy.B.a.budget m) (Time.forecastE R.alloy.B.a m)
        (Time.forecastK R.alloy.B.a m R.kit.scout (R.family.path.β N p (m+1))) ∧
      Time.forecastE R.alloy.B.a m ≤ (64:ℝ)⁻¹ * R.alloy.B.a.clock.allowance m ∧
      let y := R.alloy.B.a.clock.hatBeta (m+1)
      let P := (R.kit.scout (R.alloy.B.a.clock.J (m+1)) (R.alloy.B.a.clock.J m)).pair
      Time.forecastK R.alloy.B.a m R.kit.scout (R.family.path.β N p (m+1)) ≤
        P.C * Real.exp (-(P.r/2) * (Instrument.plain.P y)^2) := by
  intro R
  obtain ⟨l,t,Q,H,x,hx,fine,coarse⟩ := (R.tuning.receipts.held N m p hm).1
  refine ⟨l,t,Q,H,x,hx,fine,coarse,?_⟩
  have coupling : R.family.path.β N p (m+1) = (Q x).beta :=
    congrArg (fun r => r.beta) fine
  rw [coupling]
  refine ⟨local_activity_tails (H.core hm x hx), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (Time.authorized G (R.alloy.B.a.params m)).1
      (Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
  · exact strong_budget_on_band _ (zero_lt_one.trans (R.alloy.B.a.fits.delayed _)) (H.knows x hx).2.1

end OctoberRecovery

#print axioms OctoberRecovery.strong_budget_on_band
#print axioms OctoberRecovery.funded_activity_tails
