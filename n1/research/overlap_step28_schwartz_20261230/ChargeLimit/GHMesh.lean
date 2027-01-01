import ChargeLimit.GHPeriod
import ChargeLimit.GHScale

/-! Rescale the constant Cartan path by the Fourier spacing. The exact quadratic response is a sum in mesh units. -/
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

def node (k : Lattice N) := index k - corner

lemma rescaled (N : ℕ+) (i : Fin 4) (hm : m ≠ 0) (t : ℝ) :
    energy (1 : Sites N) i (mesh N*m) (mesh N*t) =
      ∑ k : Lattice N, profile i (mesh N) m (node k) t := by
  rw [energy_sum N i (mul_ne_zero (mesh_pos N).ne' hm)]
  exact Finset.sum_congr rfl fun k _ =>
    profile_scale (Change.raw (mesh_pos N).ne' m) hm i (node k) t

lemma integer_zero (N : ℕ+) (i : Fin 4) (hm : m ≠ 0) (d : ℤ) :
    (∑ k : Lattice N, profile i (mesh N) m (node k) (d:ℝ)) = 0 := by
  rw [← rescaled N i hm,vanishes N i (mul_ne_zero (mesh_pos N).ne' hm)]

lemma quad_mul (f : ℝ → ℝ) (a : ℝ) :
    quad (fun s => f (a*s)) = a^2 * quad f := by
  simpa only [one_mul] using scaled_quad f 1 a

lemma quad_sum {K : Type} [Fintype K] {f : K → ℝ → ℝ}
    (hs : ∀ k, ContDiffAt ℝ 2 (f k) 0) :
    quad (fun s => ∑ k, f k s) = ∑ k, quad (f k) := by
  have he := Screening.Jet.sum (s:=Finset.univ) fun k _ => Screening.jet (hs k)
  rw [quad,he.second,smul_smul]
  norm_num

lemma mesh_quad (N : ℕ+) (i : Fin 4) (hm : m ≠ 0) :
    mesh N^2 * uniform N i (mesh N*m) =
      ∑ k : Lattice N, quad (profile i (mesh N) m (node k)) := by
  rw [uniform,← quad_mul]
  simp_rw [rescaled N i hm]
  exact quad_sum fun k => ((profile_global i hm (mesh N) (node k)).of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))).contDiffAt

end ChargeLimit.VectorLoop.Holonomy
