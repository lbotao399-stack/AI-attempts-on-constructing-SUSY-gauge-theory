import ChargeLimit.FSFixed
import ChargeLimit.FSCellIntegral

/-! The summable AP finite part with the degree minus four continuum tail subtracted cell by cell. -/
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

def tail (i j : Fin 4) (x : Space) := if 1 ≤ ‖x‖ then lead i j x else 0
def sample (i j : Fin 4) (h : ℝ) (x : Space) := discrete i j (h*‖x‖) x
def soft (i j : Fin 4) (h : ℝ) (x : Space) := sample i j h (center x) - tail i j x
def low (N : ℕ+) (i j : Fin 4) := (boxes N).indicator (soft i j (mesh N))

lemma tail_eq (hx : x ∈ boxes N) (i j : Fin 4) :
    tail i j x = Annulus.clipped N i j x := by
  have ht := box_size hx
  simp [tail,Annulus.clipped,Annulus.shell,Annulus.mem,Set.indicator,ht]

lemma tail_int (N : ℕ+) (i j : Fin 4) : IntegrableOn (tail i j) (boxes N) :=
  (Annulus.clip_int N i j).integrableOn.congr_fun
    (fun _ hx => (tail_eq hx i j).symm) (Annulus.boxes_meas N)

lemma low_int (N : ℕ+) (i j : Fin 4) : Integrable (low N i j) :=
  ((centers_int (sample i j (mesh N)) N).sub (tail_int N i j)).integrable_indicator
    (Annulus.boxes_meas N)

lemma low_limit (i j : Fin 4) (x : Space) :
    Tendsto (fun N : ℕ+ => low N i j x) atTop (𝓝 (soft i j 0 x)) := by
  have hr := mesh_limit.mul_const ‖center x‖
  rw [zero_mul] at hr
  have hs := ((fixed_discrete x i j).tendsto.comp hr).sub (tendsto_const_nhds (x:=tail i j x))
  simp only [soft,sample,zero_mul]
  refine hs.congr' ?_
  filter_upwards [eventually_covered x] with N hn
  exact (Set.indicator_of_mem hn (soft i j (mesh N))).symm

end ChargeLimit.FiniteScreen
