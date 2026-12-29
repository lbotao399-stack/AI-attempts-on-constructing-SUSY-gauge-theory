import SpinWeights

/-!
# The trace and antisymmetric parts of a two-tensor
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

def skew (T : Theory) (W : Fin 4 → Fin 4 → T.L) (μ ν : Fin 4) := W μ ν - W ν μ

def tr (T : Theory) (W : Fin 4 → Fin 4 → T.L) := ∑ μ, W μ μ

#print axioms TraceBalance.skew
#print axioms TraceBalance.tr
end TraceBalance
