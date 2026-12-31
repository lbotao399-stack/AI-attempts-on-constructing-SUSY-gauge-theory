import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.Ring.Defs
namespace OriginalQuarter
/-! Exact natural-index parity loss calculation for CommonExpansion and
Shell; physical finite filtration and analytic estimates are separate. -/

/-- If all three engineering bounds are reduced by at most half a physical
weight to have the actual parity, an output half-step never worsens the
common expansion exponent, since a corresponding input must also fall. -/
theorem commonExpansion_parity_index (n m q n' m' q' : ℕ)
    (hn : n' ≤ n) (hn' : n ≤ n'+1)
    (hm : m' ≤ m) (hm' : m ≤ m'+1)
    (hq : q' ≤ q) (hq' : q ≤ q'+1)
    (hold : (n+m+q)%2=0) (hnew : (n'+m'+q')%2=0) :
    q'+n+m ≥ q+n'+m' := by omega

/-- When the unadjusted input exponents are retained (the fixed frame Shell
hypothesis), replacing output order by its nearest allowed parity can lose
at most half a weight. -/
theorem shell_parity_index (q q' : ℕ) (h1 : q' ≤ q) (h2 : q ≤ q'+1) :
    q'+2 ≥ q+1 := by omega

#print axioms commonExpansion_parity_index
#print axioms shell_parity_index
end OriginalQuarter
