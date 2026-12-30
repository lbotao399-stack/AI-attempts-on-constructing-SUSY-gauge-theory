import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The axial current is Hermitian: the adjoint swaps its two spinor indices. Not a clause of `SYM`, but
it follows from the multiplet, the trace equations and the unique vacuum. Upstream assumes it
(`FZ.reality`). No phase is left free, since the stress tensor is real. -/
def Stmt.AxialReal : Prop := ∀ T : Theory, Core T → ∀ α β, T.star (T.bi T.R α β) = T.bi T.R β α

end GoT
