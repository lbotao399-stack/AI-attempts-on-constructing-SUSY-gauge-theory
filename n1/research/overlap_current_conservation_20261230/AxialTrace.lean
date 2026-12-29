import BalanceData

/-!
# The difference of the two trace anomalies determines the axial divergence
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem axial_trace (s : Seed T) (d : Data T) :
    (3 * (T.a : ℂ)) • T.divR = T.r • T.Fb - T.rb • T.F := by
  have a : (T.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.a_pos.ne'
  calc
    _ = (T.a : ℂ) • ((∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR) -
        (∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR)) := by module
    _ = _ := by
      rw [d.trace, d.trace_mirror, smul_sub, smul_smul, smul_smul, mul_neg, mul_neg,
        mul_div_cancel₀ _ a, mul_div_cancel₀ _ a]
      module

#print axioms CurrentBalance.axial_trace
end CurrentBalance
