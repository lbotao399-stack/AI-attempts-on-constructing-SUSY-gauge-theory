import ChargeConservation
import StressDimension
import BalanceRead
import ReducedClaim
import Plateau

/-!
# Recover exactly the missing clauses and the original interface
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem supply_rest (s : Seed T) (d : Data T) (a : Additional T) : Rest T where
  spectrum := a.spectrum
  vacuum_norm := a.vacuum_norm
  vacuum_trans := a.vacuum_trans
  vacuum_lor := a.vacuum_lor
  vacuum_unique := a.vacuum_unique
  dim_mono := a.dim_mono
  dim_finite := a.dim_finite
  dim_top := a.dim_top
  der_dim := d.der_dim
  star_dim := a.star_dim
  rot_dim := a.rot_dim
  δ_dim := d.δ_dim
  rot_poly := a.rot_poly
  field_bound := d.field_bound
  field_star := d.field_star
  field_trans := d.field_trans
  local_odd := a.local_odd
  cyclic := a.cyclic
  charge_vacuum := a.charge_vacuum
  charge_anti := d.charge_anti
  φ_dim := d.φ_dim
  R_dim := d.R_dim
  J_dim := current_dim s d
  Θ_dim := stress_dim s d
  chiral := d.chiral
  φ_star := a.φ_star
  J_star := a.J_star
  J_trace := a.J_trace
  Jb_trace := a.Jb_trace
  trace := d.trace
  trace_mirror := d.trace_mirror
  r_ne := a.r_ne
  rb_ne := a.rb_ne
  F_ne := a.F_ne
  Fb_ne := a.Fb_ne
  Θ_symm := a.Θ_symm
  Θ_conserved := conserved_stress s d
  Θ_star := a.Θ_star
  curl_exact := a.curl_exact
  rotation_trivial := a.rotation_trivial
  expansion := a.expansion
  ring := a.ring
  condensate := a.condensate

theorem restore_all : Supply := by
  intro T s d a w
  exact LocalStress.supply s (supply_rest s d a) w

theorem recovered (w : OneWard T) : SYM T ↔ Seed T ∧ Data T ∧ Additional T :=
  ⟨fun u => ⟨seed_of u, data_of u, more_of u⟩, fun ⟨s,d,a⟩ => restore_all s d a w⟩

#print axioms CurrentBalance.supply_rest
#print axioms CurrentBalance.restore_all
#print axioms CurrentBalance.recovered
end CurrentBalance
