import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- The adjoint of the curl is a nonzero multiple of the opposite curl, which is `Q`-exact.
[MG Sector §1, "the opposite curl has exactly the adjoint bounds"] -/
def Stmt.OppositeCurl : Prop := ∀ T : Theory, Core T →
  (∃ c : ℂ, c ≠ 0 ∧ T.star T.curl = c • T.curlOpp) ∧ ∃ B ∈ T.dim 8, T.curlOpp = T.δ 0 B

end GoT
