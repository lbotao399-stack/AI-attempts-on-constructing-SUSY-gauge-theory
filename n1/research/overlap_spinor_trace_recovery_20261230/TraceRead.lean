import TraceClaim
import BalanceRead

/-!
# Read the spin inputs from the remaining conditions
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem from_reduced (c : Core T) (o : Outer T) : SpinData T where
  charge_anti := c.charge_anti
  J_trace := o.J_trace
  Jb_trace := o.Jb_trace

theorem core_of (s : SYM T) : Core T where
  der_dim := s.der_dim
  δ_dim := s.δ_dim
  field_bound := s.field_bound
  field_star := s.field_star
  field_trans := s.field_trans
  charge_anti := s.charge_anti
  φ_dim := s.φ_dim
  R_dim := s.R_dim
  chiral := s.chiral

theorem outer_of (s : SYM T) : Outer T where
  spectrum := s.spectrum
  vacuum_norm := s.vacuum_norm
  vacuum_trans := s.vacuum_trans
  vacuum_lor := s.vacuum_lor
  vacuum_unique := s.vacuum_unique
  dim_mono := s.dim_mono
  dim_finite := s.dim_finite
  dim_top := s.dim_top
  star_dim := s.star_dim
  rot_dim := s.rot_dim
  rot_poly := s.rot_poly
  local_odd := s.local_odd
  cyclic := s.cyclic
  charge_vacuum := s.charge_vacuum
  φ_star := s.φ_star
  J_star := s.J_star
  J_trace := s.J_trace
  Jb_trace := s.Jb_trace
  r_ne := s.r_ne
  rb_ne := s.rb_ne
  F_ne := s.F_ne
  Fb_ne := s.Fb_ne
  Θ_star := s.Θ_star
  curl_exact := s.curl_exact
  rotation_trivial := s.rotation_trivial
  expansion := s.expansion
  ring := s.ring
  condensate := s.condensate

#print axioms TraceBalance.from_reduced
#print axioms TraceBalance.core_of
#print axioms TraceBalance.outer_of
end TraceBalance
