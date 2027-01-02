import Su2Exchange.ShellMass

/-! Enlargement of every shell support under an arbitrary finite-range real change of coordinates. -/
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
def expandedShell (p : I → Site (n*3)) (J : ℕ) (e : Index n) :=
  univ.filter fun j => Network.length e.1.1 (p j) ≤ e.2.val + J

def rho (p : I → Site (n*3)) (j l : I) : ℝ := Network.length (p j) (p l)

def multiplicity (p : I → Site (n*3)) (s D : ℝ) : Prop :=
  ∀ x, ∑ l, Real.exp (-(s/4) * (Network.length x (p l) : ℝ)) ≤ D

def allowance (s : ℝ) (x : Site (n*3)) (p : I → Site (n*3)) (l : I) :=
  Real.exp (-(s/4) * (Network.length x (p l) : ℝ))

omit [DecidableEq I] in
theorem native_multiplicity (n : ℕ) [NeZero n] (hs : 0 < s) :
    multiplicity (n:=n) (fun l : Remaining n => l.val.val.1) s (4*siteCost (s/4)) :=
  fun x => remaining_sum x (by positivity)

omit [DecidableEq I] in
theorem pay_pair (hs : 0 ≤ s) {i j : I} {e : Index n} (hi : i ∈ expandedShell p J e)
    (hj : j ∈ expandedShell p J e) :
    Real.exp (2*(s/8)*rho (n:=n) p i j) ≤
      Real.exp (s * ((e.2.val:ℝ) + J)) *
        allowance s e.1.1 p i * allowance s e.1.1 p j := by
  have h (k : I) (hk : k ∈ expandedShell p J e) :
      (Network.length e.1.1 (p k) : ℝ) ≤ e.2.val + (J:ℝ) := by
    exact_mod_cast (mem_filter.mp hk).2
  have hd : rho (n:=n) p i j ≤ (Network.length e.1.1 (p i) : ℝ) +
      (Network.length e.1.1 (p j) : ℝ) := by
    unfold rho
    rw [Network.flip e.1.1 (p i)]
    exact_mod_cast Network.triangle (p i) e.1.1 (p j)
  rw [allowance,allowance,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hd hs,mul_le_mul_of_nonneg_left (h i hi) hs,
    mul_le_mul_of_nonneg_left (h j hj) hs]

theorem pay_one (hs : 0 ≤ s) (hp : multiplicity (n:=n) p s D)
    {i : I} {e : Index n} (hi : i ∈ expandedShell p J e) {q : ℝ} (hq : 0 ≤ q) :
    (∑ j ∈ (expandedShell p J e).erase i, q * Real.exp (2*(s/8)*rho (n:=n) p i j)) ≤
      q * Real.exp (s * ((e.2.val:ℝ) + J)) * allowance s e.1.1 p i * D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hp e.1.1)
    (mul_nonneg (by positivity) (Real.exp_pos _).le))
  rw [mul_sum]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=(expandedShell p J e).erase i)
    (fun _ => mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le))
  refine sum_le_sum fun j hj => ?_
  apply (mul_le_mul_of_nonneg_left (pay_pair hs hi (mem_erase.mp hj).2) hq).trans_eq
  unfold allowance
  ring

end XuGap.Su2Construction.Exchange
end
