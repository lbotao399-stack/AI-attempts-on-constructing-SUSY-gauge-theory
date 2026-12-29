import VacuumRead
import VacuumDerive
import MirrorNonzero
import TraceSupply

/-!
# Reconstructing the physical interface from 49 original fields and a local witness
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

open LocalStress

theorem to_outer (s : Seed T) (c : Core T) (o : Outer T) : TraceBalance.Outer T where
  spectrum := o.spectrum
  vacuum_norm := o.vacuum_norm
  vacuum_trans := o.vacuum_trans
  vacuum_unique := o.vacuum_unique
  dim_mono := o.dim_mono
  dim_finite := o.dim_finite
  dim_top := o.dim_top
  star_dim := o.star_dim
  rot_dim := o.rot_dim
  rot_poly := o.rot_poly
  local_odd := o.local_odd
  cyclic := o.cyclic
  φ_star := o.φ_star
  J_star := o.J_star
  J_trace := o.J_trace
  Jb_trace := o.Jb_trace
  r_ne := o.r_ne
  rb_ne := o.rb_ne
  F_ne := o.F_ne
  Θ_star := o.Θ_star
  curl_exact := o.curl_exact
  rotation_trivial := o.rotation_trivial
  expansion := o.expansion
  ring := o.ring
  condensate := o.condensate
  vacuum_lor := vacuum_lor o.vacuum_trans o.vacuum_unique
  charge_vacuum := charges s o.vacuum_trans
  Fb_ne := mirror s (dual_data c o) o.F_ne

theorem restore : Reduced := by
  intro T s c o w
  exact TraceBalance.restore s (to_core c) (to_outer s c o) w

theorem recovered (w : OneWard T) : SYM T ↔ Seed T ∧ Core T ∧ Outer T :=
  ⟨fun u => ⟨LocalStress.seed_of u, core_of u, outer_of u⟩,
    fun ⟨s,c,o⟩ => restore s c o w⟩

#print axioms VacuumBalance.to_outer
#print axioms VacuumBalance.restore
#print axioms VacuumBalance.recovered
end VacuumBalance
