import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
/-! Original ordered occurrence count (n+2) and fixed per-entry
cover reserve. Real exponential cover weight is paid by the same
arbitrary half-weight reserve, chosen before period. No formula-path
support assumed to be registered by this scalar statement. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioCoverSeries432(δ B α C:ℝ)
    (hδ:0≤δ)(hB:0≤B)(hsmall:δ*Real.exp (α*C)≤1/2):
    Summable (fun n:ℕ=>((n:ℝ)+2)*δ^n*B*Real.exp (α*C*((n:ℝ)+1))):=by
  let q:=δ*Real.exp (α*C)
  have hq:0≤q:=by unfold q;positivity
  have hql:‖q‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg hq]; dsimp [q];linarith
  have hs:=summable_pow_mul_geometric_of_norm_lt_one 1 hql
  have hs0:=summable_geometric_of_norm_lt_one hql
  have hn:Summable (fun n:ℕ=>((n:ℝ)+2)*q^n):=by
    have h2:=hs0.mul_left 2
    simpa only [pow_one,add_mul] using hs.add h2
  have hEq:(fun n:ℕ=>((n:ℝ)+2)*δ^n*B*Real.exp (α*C*((n:ℝ)+1)))=
      (fun n:ℕ=>(B*Real.exp (α*C))*(((n:ℝ)+2)*q^n)):=by
    funext n
    rw [show α*C*((n:ℝ)+1)=(n:ℝ)*(α*C)+α*C by ring,Real.exp_add,Real.exp_nat_mul]
    unfold q
    rw [mul_pow]
    ring
  rw [hEq]
  exact hn.mul_left _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioCoverSeries432
