import StressRest
import BalanceAdditional

/-!
# Read the two reduced records from the original hypotheses
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem data_of (u : SYM T) : Data T where
  der_dim := u.der_dim
  δ_dim := u.δ_dim
  field_bound := u.field_bound
  field_star := u.field_star
  field_trans := u.field_trans
  charge_anti := u.charge_anti
  φ_dim := u.φ_dim
  R_dim := u.R_dim
  chiral := u.chiral
  trace := u.trace
  trace_mirror := u.trace_mirror

theorem more_of (u : SYM T) : Additional T where
  spectrum := u.spectrum
  vacuum_norm := u.vacuum_norm
  vacuum_trans := u.vacuum_trans
  vacuum_lor := u.vacuum_lor
  vacuum_unique := u.vacuum_unique
  dim_mono := u.dim_mono
  dim_finite := u.dim_finite
  dim_top := u.dim_top
  star_dim := u.star_dim
  rot_dim := u.rot_dim
  rot_poly := u.rot_poly
  local_odd := u.local_odd
  cyclic := u.cyclic
  charge_vacuum := u.charge_vacuum
  φ_star := u.φ_star
  J_star := u.J_star
  J_trace := u.J_trace
  Jb_trace := u.Jb_trace
  r_ne := u.r_ne
  rb_ne := u.rb_ne
  F_ne := u.F_ne
  Fb_ne := u.Fb_ne
  Θ_symm := u.Θ_symm
  Θ_star := u.Θ_star
  curl_exact := u.curl_exact
  rotation_trivial := u.rotation_trivial
  expansion := u.expansion
  ring := u.ring
  condensate := u.condensate

#print axioms CurrentBalance.data_of
#print axioms CurrentBalance.more_of
end CurrentBalance
