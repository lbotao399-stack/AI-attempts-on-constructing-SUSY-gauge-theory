import BarPair
import BarDescent
import SpinDerive
import TraceClaim

/-!
# Dotted-current conservation and recovery of the smaller current inputs
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem bar_conserved (s : Seed T) (d : CurrentBalance.Data T) (u : SpinData T)
    (a : Fin 2) : ∑ μ, T.der μ (T.Jb μ a) = 0 := by
  have k := pair_mirror s a
  rw [axial_bar s d u a] at k
  have e : (2 : ℂ) • ∑ μ, T.der μ (T.Jb μ a) = 0 := by
    rw [k]
    unfold mirror
    module
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

theorem input (s : Seed T) (c : Core T) (p : SpinData T) : CurrentBalance.Data T where
  der_dim := c.der_dim
  δ_dim := c.δ_dim
  field_bound := c.field_bound
  field_star := c.field_star
  field_trans := c.field_trans
  charge_anti := c.charge_anti
  φ_dim := c.φ_dim
  R_dim := c.R_dim
  chiral := c.chiral
  trace := (derive s p).1
  trace_mirror := (derive s p).2.1

#print axioms TraceBalance.bar_conserved
#print axioms TraceBalance.input
end TraceBalance
