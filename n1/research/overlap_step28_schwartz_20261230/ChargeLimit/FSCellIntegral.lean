import ChargeLimit.FSGrid

/-! Exact rewriting of arbitrary finite AP sums as integrals over the actual half-open cells. -/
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

lemma cell_int (f : Space → ℝ) (k : Lattice N) : IntegrableOn (fun x => f (center x)) (cell k) := by
  have hv : volume (cell k) < ⊤ := by rw [Annulus.unit_volume]; simp
  have hh : IntegrableOn (fun _ => f (index k)) (cell k) := integrableOn_const hv.ne
  exact hh.congr_fun (fun _ hx => congrArg f (center_eq hx).symm) (Annulus.cell_meas _)

lemma centers_int (f : Space → ℝ) (N : ℕ+) :
    IntegrableOn (fun x => f (center x)) (boxes N) :=
  integrableOn_finite_iUnion.mpr (cell_int f)

lemma centers_sum (f : Space → ℝ) (N : ℕ+) :
    (∫ x in boxes N, f (center x)) = ∑ k : Lattice N, f (index k) := by
  rw [boxes,integral_iUnion_fintype Annulus.cell_meas (Annulus.disjoint N) (cell_int f)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (∫ x in cell k, f (center x)) = ∫ _ in cell k, f (index k) :=
    setIntegral_congr_fun (Annulus.cell_meas k) fun x hx => congrArg f (center_eq hx)
  rw [he,setIntegral_const,Measure.real,Annulus.unit_volume,ENNReal.toReal_one,one_smul]

lemma box_size (hx : x ∈ boxes N) : ‖x‖ ≤ 2*(N.val:ℝ) := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  have h : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  linarith [Annulus.near hk,norm_le_norm_sub_add x (index k),(Annulus.range k).2]

end ChargeLimit.FiniteScreen
