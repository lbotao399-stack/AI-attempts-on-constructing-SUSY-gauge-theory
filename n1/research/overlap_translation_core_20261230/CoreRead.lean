import CoreDense
import CoreReduced

/-!
# Read the norm assumption from the original theory
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

theorem outer_of (a : SYM T) : Outer T where
  vacuum_norm := a.vacuum_norm
  vacuum_trans := a.vacuum_trans
  vacuum_unique := a.vacuum_unique
  dim_mono := a.dim_mono
  dim_finite := a.dim_finite
  dim_top := a.dim_top
  star_dim := a.star_dim
  rot_dim := a.rot_dim
  rot_poly := a.rot_poly
  total := total_of_sym a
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

#print axioms LocalCore.outer_of
end LocalCore
