import ChargeLimit.FSHighLimit

/-! Reassemble the exact signed overlap vacuum on the moving AP boxes into two convergent integrals and one elementary logarithm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

def subtraction (i j : Fin 4) :=
  (∫ x, soft i j 0 x) + (∫ x, boundPart i j x) + Annulus.charge * Real.log 4

lemma sum_split (n : 4 ≤ N.val) (cut : Lattice N) (i j : Fin 4) :
    mesh N ^ 2 * Screening.vacuum cut i j =
      (∑ k : Lattice N, discrete i j (rad k) (index k)) +
      (∑ k : Lattice N, correction i j (rad k) (index k)) := by
  rw [Screening.discrete (by omega : 1 < N.val),Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [discrete,sub_add_cancel,lattice_eq]

theorem reassemble (e : i ≠ j) (n : 4 ≤ N.val) (cut : Lattice N) :
    mesh N ^ 2 * Screening.vacuum cut i j + Annulus.charge * Real.log N.val =
      (∫ x, low N i j x) + (∫ x, high N i j x) + Annulus.charge * Real.log 4 := by
  rw [sum_split n cut,low_eq,high_integral n,pack_eq,core_integral e n]
  ring

theorem vacuum_limit (e : i ≠ j) {α : Type} {l : Filter α} {n : α → ℕ+}
    (hn : Tendsto (fun y => (n y).val) l atTop) (cut : ∀ y, Lattice (n y)) :
    Tendsto (fun y => mesh (n y)^2 * Screening.vacuum (cut y) i j +
      Annulus.charge * Real.log (n y).val) l (𝓝 (subtraction i j)) := by
  have hN : Tendsto n l atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    exact hn.eventually (eventually_ge_atTop N.val)
  have hh := ((low_convergence e).add (high_limit i j)).add
    (tendsto_const_nhds (x:=Annulus.charge * Real.log 4))
  refine (hh.comp hN).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 4)] with y hy
  exact (reassemble e hy (cut y)).symm

end ChargeLimit.FiniteScreen
