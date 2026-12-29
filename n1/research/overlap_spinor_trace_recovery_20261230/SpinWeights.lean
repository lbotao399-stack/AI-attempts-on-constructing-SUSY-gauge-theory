import GoT.Defs

/-!
# The two chiral contractions
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

def row (a b : Fin 2) (μ ν : Fin 4) : ℂ :=
  tm μ 1 b * tm ν 0 a - tm μ 0 b * tm ν 1 a

def col (a b : Fin 2) (μ ν : Fin 4) : ℂ :=
  tm μ b 1 * tm ν a 0 - tm μ b 0 * tm ν a 1

def test (T : Theory) (c : Fin 4 → Fin 4 → ℂ) (W : Fin 4 → Fin 4 → T.L) :=
  ∑ μ, ∑ ν, c μ ν • W μ ν

def up (T : Theory) (μ ν : Fin 4) :=
  T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν

def down (T : Theory) (μ ν : Fin 4) :=
  T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν

#print axioms TraceBalance.row
#print axioms TraceBalance.col
#print axioms TraceBalance.test
#print axioms TraceBalance.up
#print axioms TraceBalance.down
end TraceBalance
