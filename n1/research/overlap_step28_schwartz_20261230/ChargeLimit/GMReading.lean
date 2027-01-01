import ChargeLimit.GMIntegral
import ChargeLimit.GXRegular

/-! A finite-volume observable using only the complete finite matrix determinants at the three commensurate momenta. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}
open FiniteScreen (openCube closedCube cube_ae open_eventually outside_eventually)
open FiniteDet (full)

def traceAt (N : ℕ+) (i j : Fin 4) (m : ℝ) (d : ℤ) :=
  FiniteDet.mixed (full N i j (mesh N * m) d)

def reading (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  ((traceAt N i j m 1 + traceAt N i j m (-1))/2 - traceAt N i j m 0) /
    ((N.val:ℝ)^4 * mesh N^2)

lemma trace_at (N : ℕ+) (i j : Fin 4) (hm : m ≠ 0) (d : ℤ) :
    traceAt N i j m d =
      (mesh N)⁻¹^2 * ∑ k : Lattice N, total i j (mesh N) m (index k - corner) d := by
  have hh := (mesh_pos N).ne'
  rw [traceAt,FiniteDet.mixed,(FiniteDet.full_loop N i j (mul_ne_zero hh hm) d).outer.deriv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (d:ℝ)]
  exact (Change.raw hh m).total_eq i j (index k - corner) d

theorem reading_eq (N : ℕ+) (i j : Fin 4) (hm : m ≠ 0) :
    reading N i j m = (∫ x, gridPart N i j m x) / zoneVolume := by
  have hn := period_pos N
  have hh := mesh_pos N
  have hw : 2*Real.pi = (N.val:ℝ)*mesh N := by rw [mesh]; field_simp
  simp only [reading,trace_at N i j hm,grid_sum,value,Screening.even,Int.cast_neg,Int.cast_one,
    Int.cast_zero,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  rw [zoneVolume,hw]
  field_simp

end ChargeLimit.VectorLoop.MeshLimit
