import ChargeLimit.GHEnergy

/-! Integer shifts at the mesh scale permute every charged colour sum, including the crossing through the cut of the zone. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m₀ : ℝ} {p : Base}
open FiniteDet (period_vector period_ghost translate)

lemma price_period (c : Root) (i : Fin 4) (h : ℝ) (he : z 1 u = z 1 v) :
    price c i 1 h u = price c i 1 h v := by
  rw [price,price,(period_vector _ _ _).base he,(period_ghost _ _ _).base he]

lemma step (i : Fin 4) (c : Root) (d : ℤ) (k : Lattice N) :
    z 1 (momentum (translate N i (wt c*d) k)) =
      z 1 (shift c i (mesh N * (d:ℝ)) (momentum k)) := by
  rw [FiniteDet.wrap,FiniteDet.wave,shift,Int.cast_mul,mul_assoc,mul_comm (d:ℝ)]

theorem lattice_period (N : ℕ+) (i : Fin 4) (h : ℝ) (d : ℤ) :
    (∑ k : Lattice N, profile i 1 h (momentum k) (mesh N * (d:ℝ))) = 0 := by
  unfold profile
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact (Finset.sum_congr rfl (fun k _ => (price_period c i h (step i c d k)).symm)).trans
    (Equiv.sum_comp (translate N i (wt c*d)) (fun k => price c i 1 h (momentum k)))

theorem vanishes (N : ℕ+) (i : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    RealWave.energy (1 : Screening.Sites N) i h (mesh N * (d:ℝ)) = 0 := by
  rw [energy_sum N i hh,lattice_period]

end ChargeLimit.VectorLoop.Holonomy
