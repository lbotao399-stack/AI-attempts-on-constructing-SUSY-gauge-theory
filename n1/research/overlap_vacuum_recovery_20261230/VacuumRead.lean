import VacuumReduced
import TraceClaim
import MirrorClaim

/-!
# Factor maps at the unchanged theory
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

theorem to_core (c : Core T) : TraceBalance.Core T where
  der_dim := c.der_dim
  δ_dim := c.δ_dim
  field_bound := c.field_bound
  field_star := c.field_star
  field_trans := c.field_trans
  charge_anti := c.charge_anti
  φ_dim := c.φ_dim
  R_dim := c.R_dim
  chiral := c.chiral

theorem dual_data (c : Core T) (o : Outer T) : AdjointData T where
  field_star := c.field_star
  φ_star := o.φ_star

theorem core_of (a : SYM T) : Core T where
  der_dim := a.der_dim
  δ_dim := a.δ_dim
  field_bound := a.field_bound
  field_star := a.field_star
  field_trans := a.field_trans
  charge_anti := a.charge_anti
  φ_dim := a.φ_dim
  R_dim := a.R_dim
  chiral := a.chiral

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
  local_odd := a.local_odd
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

#print axioms VacuumBalance.to_core
#print axioms VacuumBalance.dual_data
#print axioms VacuumBalance.core_of
#print axioms VacuumBalance.outer_of
end VacuumBalance
