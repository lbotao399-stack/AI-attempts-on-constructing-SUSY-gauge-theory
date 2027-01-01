import ChargeLimit.Brillouin.Tile

/-! Each physical node belongs to the principal zone. Its distance to the input point and its distance from zero have explicit bounds. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

def node (k : Paper.Lattice N) : Space := (N.val:ℝ)⁻¹ • index k

lemma node_eq (k : Paper.Lattice N) : angle (node k) = momentum k := by
  rw [Annulus.physical,angle]
  change _ • ((N.val:ℝ)⁻¹ • (index k).ofLp) = _
  rw [smul_smul,Screening.mesh,div_eq_mul_inv]

lemma sample_eq (k : Paper.Lattice N) : symbol (node k) = eigen k := by
  rw [symbol,node_eq]
  rfl

lemma node_mem (k : Paper.Lattice N) : node k ∈ closedCube := by
  have hh := period_pos N
  intro i
  simp only [node,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hh),
    inv_mul_le_iff₀ hh]
  exact (Annulus.center_bounds k i).2.trans_eq (by ring)

lemma node_large (k : Paper.Lattice N) : (N.val:ℝ)⁻¹ ≤ ‖node k‖ := by
  rw [node,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (period_pos N))]
  exact le_mul_of_one_le_right (inv_pos.mpr (period_pos N)).le (Annulus.range k).1

def pick (N : ℕ+) (p : Space) := (N.val:ℝ)⁻¹ • center (place N p)

theorem choice (N : ℕ+) (hp : p ∈ tile) : ∃ k : Paper.Lattice N, pick N p = node k := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp ((tile_eq N p).mpr hp)
  exact ⟨k,congrArg ((N.val:ℝ)⁻¹ • ·) (center_eq hk)⟩

end ChargeLimit.Brillouin
