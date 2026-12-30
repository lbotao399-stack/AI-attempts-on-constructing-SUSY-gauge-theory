import CoreRead
import CoreEnergy
import ConeSupply

/-!
# Original density clause recovered before restoring the theory
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open LocalStress

theorem to_outer (c : VacuumBalance.Core T) (o : Outer T) : SUSYCone.Outer T where
  vacuum_norm := o.vacuum_norm
  vacuum_trans := o.vacuum_trans
  vacuum_unique := o.vacuum_unique
  dim_mono := o.dim_mono
  dim_finite := o.dim_finite
  dim_top := o.dim_top
  star_dim := o.star_dim
  rot_dim := o.rot_dim
  rot_poly := o.rot_poly
  cyclic := cyclic ⟨o.vacuum_trans, c.field_trans⟩ o.total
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
  exact SUSYCone.restore s c (to_outer c o) w

theorem recovered (w : OneWard T) : SYM T ↔ Seed T ∧ VacuumBalance.Core T ∧ Outer T :=
  ⟨fun u => ⟨LocalStress.seed_of u, VacuumBalance.core_of u, outer_of u⟩,
    fun ⟨s,c,o⟩ => restore s c o w⟩

#print axioms LocalCore.to_outer
#print axioms LocalCore.restore
#print axioms LocalCore.recovered
end LocalCore
