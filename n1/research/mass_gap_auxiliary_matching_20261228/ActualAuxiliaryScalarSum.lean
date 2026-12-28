import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
namespace XuGap.ActualAuxiliaryScalarSum
noncomputable section
open Filter Topology

/-- The geometric growth in Functional(2) gives a linear lower
bound on the cover rate, uniform in cutoff. -/
theorem rate_linear (u : ℕ→ℝ) (u0 : ℝ) (hu0:0≤u0) (h0:u0≤u 0)
    (hg:∀ s,3*u s≤u (s+1)) :
    ∀ s:ℕ,u0+(s:ℝ)*u0≤u s := by
  intro s
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    have hs : 0≤(s:ℝ)*u0 := by positivity
    push_cast
    linarith [hg s]

/-- Uniform scalar root sums for the actual comparison (4), assuming
the root/column polynomial reserve is paid at the same level. -/
theorem emitted_scalar_summable (u P S : ℕ→ℝ) (c u0 : ℝ)
    (hc:0<c) (hu0:0<u0) (h0:u0≤u 0)
    (hg:∀ s,3*u s≤u (s+1))
    (hS:∀ s,‖S s‖≤P s*Real.exp (-c*u s))
    (hreserve:∀ s,P s≤Real.exp (c*u s/2)) :
    Summable S := by
  have hrate := rate_linear u u0 hu0.le h0 hg
  let r := Real.exp (-c*u0/2)
  have hr0 : 0<r := Real.exp_pos _
  have hr1 : r<1 := by
    dsimp [r]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hs : Summable (fun n:ℕ=>r^n) := summable_geometric_of_norm_lt_one (by
    rwa [Real.norm_eq_abs,abs_of_pos hr0])
  have hb (s:ℕ) : ‖S s‖≤r^s := by
    calc
      ‖S s‖ ≤ P s*Real.exp (-c*u s) := hS s
      _ ≤ Real.exp (c*u s/2)*Real.exp (-c*u s) :=
        mul_le_mul_of_nonneg_right (hreserve s) (Real.exp_pos _).le
      _ = Real.exp (-c*u s/2) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((s:ℝ)*(-c*u0/2)) := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left (hrate s) (show 0≤c from hc.le)
        nlinarith [mul_nonneg hc.le hu0.le]
      _ = r^s := by rw [Real.exp_nat_mul]
  exact Summable.of_norm_bounded (fun n:ℕ=>r^n) hs hb

end
end XuGap.ActualAuxiliaryScalarSum
#print axioms XuGap.ActualAuxiliaryScalarSum.rate_linear
#print axioms XuGap.ActualAuxiliaryScalarSum.emitted_scalar_summable
