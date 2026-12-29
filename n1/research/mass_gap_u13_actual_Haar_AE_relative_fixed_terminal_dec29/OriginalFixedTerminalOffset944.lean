import Mathlib.Tactic

/-! Same physical extensive offset rescaled to fixed terminal side.
A local per-cell difference is summed only on fixed auxiliary volume,
never on the larger physical side. This is the exact numerical receiver
of the original Boxes.comp normalization, not a source for that difference. -/
namespace XuGap
noncomputable section
open scoped BigOperators
open Finset
set_option maxHeartbeats 1200000

theorem originalFixedTerminalGeometric944 (q : ℝ) (hq : 0 ≤ q) (hql : q < 1) :
    ∀ N:ℕ, ∑ j∈range N,q^j ≤ (1-q)⁻¹ := by
  intro N
  have hp : 0 < 1-q:=by linarith
  rw [←one_div]
  apply (le_div_iff₀ hp).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq _)

theorem originalFixedTerminalPerCell944 (n m L K : ℝ) (hn : 0 < n) (hm : 0 < m) (hL:1 < L)
    (s:ℕ) (dP dA:ℝ)
    (hcell: |dP/(n*L^s)^4-dA/(m*L^s)^4|≤K/(n*L^s)^6):
    |dP-(n/m)^4*dA|≤(K/n^2)*((L^2)⁻¹)^s := by
  have hl:0 < L:=by linarith
  have hnp:0 < (n*L^s)^4:=by positivity
  have h:=mul_le_mul_of_nonneg_right hcell hnp.le
  have eq:(dP/(n*L^s)^4-dA/(m*L^s)^4)*(n*L^s)^4=dP-(n/m)^4*dA:=by
    field_simp
    ring
  have hL0 : L^s ≠ 0 := pow_ne_zero _ hl.ne'
  have eq' : |dP-(n/m)^4*dA| =
      |dP/(n*L^s)^4-dA/(m*L^s)^4| *(n*L^s)^4 :=by
    rw [←eq,abs_mul,abs_of_pos hnp]
  rw [eq']
  refine h.trans_eq ?_
  rw [inv_pow,←pow_mul,show 2*s=s*2 by omega,pow_mul]
  field_simp [hn.ne', hL0]
  ring

theorem originalFixedTerminalOffsetBudget944 (n m L K:ℝ) (hn:0 < n) (hm:0 < m)
    (hL:1 < L) (hK:0 ≤ K) (uP uA:ℕ→ℝ)
    (hcell:∀ s, |(uP (s+1)-uP s)/(n*L^s)^4-
      (uA (s+1)-uA s)/(m*L^s)^4|≤K/(n*L^s)^6):
    ∀ N:ℕ, |(uP N-(n/m)^4*uA N)-(uP 0-(n/m)^4*uA 0)|≤
      (K/n^2)*(1-(L^2)⁻¹)⁻¹:=by
  let r:ℝ:=(n/m)^4
  let q:ℝ:=(L^2)⁻¹
  have hq:0 ≤ q:=by dsimp [q];positivity
  have hql:q < 1:=by dsimp [q]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hstep (s:ℕ):|(uP (s+1)-r*uA (s+1))-(uP s-r*uA s)|≤(K/n^2)*q^s:=by
    rw [show (uP (s+1)-r*uA (s+1))-(uP s-r*uA s)=
      (uP (s+1)-uP s)-r*(uA (s+1)-uA s) by ring]
    exact originalFixedTerminalPerCell944 n m L K hn hm hL s _ _ (hcell s)
  have htel : ∀ N:ℕ, |(uP N-r*uA N)-(uP 0-r*uA 0)| ≤
      (K/n^2)*∑ s∈range N,q^s:=by
    intro N
    induction N with
    | zero=>simp
    | succ N ih=>
      rw [sum_range_succ,mul_add]
      have eq:(uP (N+1)-r*uA (N+1))-(uP 0-r*uA 0)=
        ((uP N-r*uA N)-(uP 0-r*uA 0))+((uP (N+1)-r*uA (N+1))-(uP N-r*uA N)):=by ring
      rw [eq]
      exact (abs_add_le _ _).trans (add_le_add ih (hstep N))
  intro N
  exact (htel N).trans (mul_le_mul_of_nonneg_left
    (originalFixedTerminalGeometric944 q hq hql N) (div_nonneg hK (sq_nonneg _)))

#print axioms originalFixedTerminalGeometric944
#print axioms originalFixedTerminalPerCell944
#print axioms originalFixedTerminalOffsetBudget944
end
end XuGap
