import Su2Exchange.Expansion

/-! The sum over all incident shells, including sites at the enlarged range, has no dependence on the torus size. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}

variable {p : I → Site (n*3)} {J : ℕ} {D : ℝ}

def uniformFactors (n : ℕ) (s Q : ℝ) (e : Index n) :=
  Q * Real.exp (-(3*s/2) * e.2.val)

def rowCost (s D : ℝ) (J : ℕ) :=
  Real.exp (s*J) * D * slotCost (s/4) * (1-Real.exp (-(s/2)))⁻¹

omit [DecidableEq I] [Fintype I] in
theorem allowance_sum (hs : 0 < s) (p : I → Site (n*3)) (i : I) :
    ∑ x : Slot (n*3), allowance s x.1 p i ≤ slotCost (s/4) := by
  simp only [allowance,Network.flip _ (p i)]
  exact slots_sum _ (by positivity)

theorem finite_geometric (hs : 0 < s) (k : ℕ) :
    ∑ j : Fin k, Real.exp (-(s/2) * (j.val:ℝ)) ≤ (1-Real.exp (-(s/2)))⁻¹ := by
  have hs' := Real.exp_lt_one_iff.mpr (show -(s/2) < 0 by linarith)
  have h := (summable_geometric_of_lt_one (Real.exp_pos _).le hs').sum_le_tsum
    (range k) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hs'] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp (-(s/2) * (j:ℝ)))]
  exact le_trans (le_of_eq (sum_congr rfl fun j _ => by rw [mul_comm,Real.exp_nat_mul])) h

theorem expanded_row (hs : 0 < s) (hp : multiplicity (n:=n) p s D) (hD : 0 ≤ D)
    (J : ℕ) (i : I) {Q : ℝ} (hq : 0 ≤ Q) :
    Row (expandedShell p J) (uniformFactors n s Q) (rho (n:=n) p) (2*(s/8)) i ≤
      Q * rowCost s D J := by
  let u := fun x : Slot (n*3) => allowance s x.1 p i
  let a := fun k : Fin (depth n) => Real.exp (-(s/2) * (k.val:ℝ))
  let C := Q * Real.exp (s*J) * D
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ : ∑ e : Index n, C * u e.1 * a e.2 ≤ Q * rowCost s D J := by
    rw [Fintype.sum_prod_type (fun e : Index n => C*u e.1*a e.2)]
    simp only [← mul_sum,← sum_mul]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (allowance_sum hs p i) hC)
      (finite_geometric hs (depth n)) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (mul_nonneg hC (cost_pos (by positivity)).le)).trans_eq
    unfold C rowCost
    ring
  apply le_trans _ h₁
  unfold Row
  apply le_trans _ (sum_le_univ_sum_of_nonneg
    (s:=univ.filter fun e => i ∈ expandedShell p J e)
    (fun _ => mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le))
  refine sum_le_sum fun e he => ?_
  have hq' : 0 ≤ uniformFactors n s Q e := mul_nonneg hq (Real.exp_pos _).le
  apply (pay_one hs.le hp (mem_filter.mp he).2 hq').trans_eq
  unfold uniformFactors allowance C
  rw [mul_assoc Q,← Real.exp_add,show -(3*s/2) * (e.2.val:ℝ) + s * ((e.2.val:ℝ)+J) =
    s*J + -(s/2) * (e.2.val:ℝ) by ring,Real.exp_add]
  ring

end XuGap.Su2Construction.Exchange
end
