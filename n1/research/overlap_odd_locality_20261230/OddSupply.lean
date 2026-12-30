import OddRead
import OddDerive
import VacuumSupply

/-!
# Restoring the theory from 48 original fields and the single-insertion Ward condition
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

theorem to_outer (s : Seed T) (c : VacuumBalance.Core T) (o : Outer T) :
    VacuumBalance.Outer T where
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
  local_odd := locality s (current_input s c o) o.vacuum_trans o.vacuum_unique o.cyclic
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

theorem restore : Reduced := by
  intro T s c o w
  exact VacuumBalance.restore s c (to_outer s c o) w

theorem recovered (w : OneWard T) : SYM T ↔ Seed T ∧ VacuumBalance.Core T ∧ Outer T :=
  ⟨fun u => ⟨LocalStress.seed_of u, VacuumBalance.core_of u, outer_of u⟩,
    fun ⟨s,c,o⟩ => restore s c o w⟩

#print axioms OddLocal.to_outer
#print axioms OddLocal.restore
#print axioms OddLocal.recovered
end OddLocal
