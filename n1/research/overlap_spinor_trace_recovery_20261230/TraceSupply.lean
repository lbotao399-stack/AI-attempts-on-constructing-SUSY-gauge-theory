import TraceRead
import SpinDerive
import BalanceSupply

/-!
# Recover the unchanged physical interface after deriving the two traces and symmetry
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem current_input (s : Seed T) (c : Core T) (o : Outer T) : CurrentBalance.Data T where
  der_dim := c.der_dim
  δ_dim := c.δ_dim
  field_bound := c.field_bound
  field_star := c.field_star
  field_trans := c.field_trans
  charge_anti := c.charge_anti
  φ_dim := c.φ_dim
  R_dim := c.R_dim
  chiral := c.chiral
  trace := (derive s (from_reduced c o)).1
  trace_mirror := (derive s (from_reduced c o)).2.1

theorem other_input (s : Seed T) (c : Core T) (o : Outer T) : CurrentBalance.Additional T where
  spectrum := o.spectrum
  vacuum_norm := o.vacuum_norm
  vacuum_trans := o.vacuum_trans
  vacuum_lor := o.vacuum_lor
  vacuum_unique := o.vacuum_unique
  dim_mono := o.dim_mono
  dim_finite := o.dim_finite
  dim_top := o.dim_top
  star_dim := o.star_dim
  rot_dim := o.rot_dim
  rot_poly := o.rot_poly
  local_odd := o.local_odd
  cyclic := o.cyclic
  charge_vacuum := o.charge_vacuum
  φ_star := o.φ_star
  J_star := o.J_star
  J_trace := o.J_trace
  Jb_trace := o.Jb_trace
  r_ne := o.r_ne
  rb_ne := o.rb_ne
  F_ne := o.F_ne
  Fb_ne := o.Fb_ne
  Θ_star := o.Θ_star
  curl_exact := o.curl_exact
  rotation_trivial := o.rotation_trivial
  expansion := o.expansion
  ring := o.ring
  condensate := o.condensate
  Θ_symm := (derive s (from_reduced c o)).2.2

theorem restore : Reduced := by
  intro T s c o w
  exact CurrentBalance.restore_all s (current_input s c o) (other_input s c o) w

theorem recovered (w : OneWard T) : SYM T ↔ Seed T ∧ Core T ∧ Outer T :=
  ⟨fun u => ⟨LocalStress.seed_of u, core_of u, outer_of u⟩,
   fun ⟨s,c,o⟩ => restore s c o w⟩

#print axioms TraceBalance.current_input
#print axioms TraceBalance.other_input
#print axioms TraceBalance.restore
#print axioms TraceBalance.recovered
end TraceBalance
