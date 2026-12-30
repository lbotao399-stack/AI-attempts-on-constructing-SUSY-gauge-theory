import ConeRead
import ConeDerive
import OddSupply

/-!
# Restoring the original physical interface without a separate spectral support premise
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open LocalStress

theorem to_outer (s : Seed T) (o : Outer T) : OddLocal.Outer T where
  spectrum := spectrum (charges s)
  vacuum_norm := o.vacuum_norm
  vacuum_trans := o.vacuum_trans
  vacuum_unique := o.vacuum_unique
  dim_mono := o.dim_mono
  dim_finite := o.dim_finite
  dim_top := o.dim_top
  star_dim := o.star_dim
  rot_dim := o.rot_dim
  rot_poly := o.rot_poly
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
  exact OddLocal.restore s c (to_outer s o) w

theorem recovered (w : OneWard T) : SYM T ↔ Seed T ∧ VacuumBalance.Core T ∧ Outer T :=
  ⟨fun u => ⟨LocalStress.seed_of u, VacuumBalance.core_of u, outer_of u⟩,
    fun ⟨s,c,o⟩ => restore s c o w⟩

#print axioms SUSYCone.to_outer
#print axioms SUSYCone.restore
#print axioms SUSYCone.recovered
end SUSYCone
