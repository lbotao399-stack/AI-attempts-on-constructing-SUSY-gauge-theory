import OddReduced
import TraceRead
import VacuumRead
import SpinDerive

/-!
# Spinor trace input for the locality theorem without any odd commutation premise
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

theorem spin_input (c : VacuumBalance.Core T) (o : Outer T) : TraceBalance.SpinData T where
  charge_anti := c.charge_anti
  J_trace := o.J_trace
  Jb_trace := o.Jb_trace

theorem current_input (s : Seed T) (c : VacuumBalance.Core T) (o : Outer T) : CurrentBalance.Data T where
  der_dim := c.der_dim
  δ_dim := c.δ_dim
  field_bound := c.field_bound
  field_star := c.field_star
  field_trans := c.field_trans
  charge_anti := c.charge_anti
  φ_dim := c.φ_dim
  R_dim := c.R_dim
  chiral := c.chiral
  trace := (TraceBalance.derive s (spin_input c o)).1
  trace_mirror := (TraceBalance.derive s (spin_input c o)).2.1

theorem outer_of (a : SYM T) : Outer T where
  spectrum := a.spectrum
  vacuum_norm := a.vacuum_norm
  vacuum_trans := a.vacuum_trans
  vacuum_unique := a.vacuum_unique
  dim_mono := a.dim_mono
  dim_finite := a.dim_finite
  dim_top := a.dim_top
  star_dim := a.star_dim
  rot_dim := a.rot_dim
  rot_poly := a.rot_poly
  cyclic := a.cyclic
  φ_star := a.φ_star
  J_star := a.J_star
  J_trace := a.J_trace
  Jb_trace := a.Jb_trace
  r_ne := a.r_ne
  rb_ne := a.rb_ne
  F_ne := a.F_ne
  Θ_star := a.Θ_star
  curl_exact := a.curl_exact
  rotation_trivial := a.rotation_trivial
  expansion := a.expansion
  ring := a.ring
  condensate := a.condensate

#print axioms OddLocal.spin_input
#print axioms OddLocal.current_input
#print axioms OddLocal.outer_of
end OddLocal
