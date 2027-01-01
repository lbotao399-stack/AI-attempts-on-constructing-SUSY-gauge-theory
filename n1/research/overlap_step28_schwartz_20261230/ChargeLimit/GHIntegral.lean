import ChargeLimit.GHError

/-! Period cells for the holonomy correction, including a uniformly bounded finite inner set. -/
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
variable {N : ℕ+} {i j a b n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m R : ℝ} {p : Base}
open FiniteScreen (period_pos real_top mesh_limit eventually_four)
open FiniteDet (corner)
open Screening (quad Sites)
open RealWave (energy uniform waves)

def grid (N : ℕ+) (i : Fin 4) (m : ℝ) :=
  (boxes N).indicator (fun x => correction i m (mesh N) (MeshLimit.sample x))

def limit (i : Fin 4) (m : ℝ) (x : Space) := correction i m 0 (MeshLimit.sample x)

lemma grid_int (N : ℕ+) (i : Fin 4) (m : ℝ) : Integrable (grid N i m) :=
  (FiniteScreen.centers_int (fun x => correction i m (mesh N) (x-corner)) N).integrable_indicator
    (Annulus.boxes_meas N)

lemma grid_sum (N : ℕ+) (i : Fin 4) (m : ℝ) :
    (∫ x, grid N i m x) = ∑ k : Lattice N, correction i m (mesh N) (node k) := by
  rw [grid,integral_indicator (Annulus.boxes_meas N)]
  exact FiniteScreen.centers_sum (fun x => correction i m (mesh N) (x-corner)) N

lemma pointwise (hm : 0 < m) (i : Fin 4) (x : Space) :
    Tendsto (fun N => grid N i m x) atTop (𝓝 (limit i m x)) := by
  refine ((correction_cont i hm.ne' (MeshLimit.sample x)).tendsto.comp mesh_limit).congr' ?_
  filter_upwards [FiniteScreen.eventually_covered x] with N hn
  rw [grid,Set.indicator_of_mem hn]
  rfl

lemma finite_bound (hm : 0 < m) (i : Fin 4) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ+ in atTop, ∀ x : Space, ‖x‖ ≤ R →
      |correction i m (mesh N) (MeshLimit.sample x)| ≤ B := by
  obtain ⟨P,n,hR⟩ := (eventually_four.and (real_top.eventually (eventually_ge_atTop (4*R)))).exists
  change 4*R ≤ (P.val:ℝ) at hR
  let f (k : Lattice P) := |correction i m 0 (index k - corner)| + 1
  have hf (k : Lattice P) : 0 ≤ f k := by unfold f; positivity
  have hh (k : Lattice P) : ∀ᶠ N in atTop,
      |correction i m (mesh N) (index k - corner)| ≤ f k :=
    (((correction_cont i hm.ne' (index k - corner)).tendsto.comp mesh_limit).abs).eventually
      (ge_mem_nhds (lt_add_one _))
  refine ⟨∑ k, f k,Finset.sum_nonneg (fun k _ => hf k),?_⟩
  filter_upwards [eventually_all.mpr hh] with N hn
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (Annulus.covered (x:=x) n (by linarith))
  rw [MeshLimit.sample,FiniteScreen.center_eq hk]
  exact (hn k).trans (Finset.single_le_sum (fun a _ => hf a) (Finset.mem_univ k))

end ChargeLimit.VectorLoop.Holonomy
