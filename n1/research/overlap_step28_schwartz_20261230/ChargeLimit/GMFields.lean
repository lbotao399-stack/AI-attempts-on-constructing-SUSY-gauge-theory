import ChargeLimit.GMOrigin
import ChargeLimit.FSAssemble

/-! Mesh units for the exact symmetric external difference and the comparison integral. The physical mass is m times the Fourier spacing. -/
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

def value (i j : Fin 4) (m h : ℝ) (x : Space) := Screening.even (total i j h m x) 1

def sample (x : Space) := center x - corner

def rect (N : ℕ+) := (fun x : Space => mesh N • x) ⁻¹' zone

def overlap (N : ℕ+) := boxes N ∩ rect N

def low (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  (overlap N).indicator (fun x => value i j m (mesh N) (sample x) - coefficient i j (mesh N) m x)

def remainder (i j : Fin 4) (m : ℝ) (x : Space) :=
  value i j m 0 (sample x) - coefficient i j 0 m x

lemma value_cont (hm : m ≠ 0) (i j : Fin 4) (x : Space) :
    ContinuousAt (fun h => value i j m h x) 0 :=
  (((origin hm i j x 1).continuousAt.add
    (origin hm i j x (-1)).continuousAt).div_const 2).sub (origin hm i j x 0).continuousAt

lemma coeff_cont (hm : m ≠ 0) (i j : Fin 4) (x : Space) :
    ContinuousAt (fun h => coefficient i j h m x) 0 :=
  (coefficient_s i j contDiffAt_id contDiffAt_const contDiffAt_const (Or.inl hm)).continuousAt

lemma rect_meas (N : ℕ+) : MeasurableSet (rect N) :=
  zone_meas.preimage (by fun_prop)

lemma in_rect (hx : ‖x‖ ≤ (N.val:ℝ)/4) : x ∈ rect N := by
  intro i
  have he : ‖mesh N • x‖ ≤ Real.pi := by
    rw [dilated_norm (mesh_pos N)]
    refine (mul_le_mul_of_nonneg_left hx (mesh_pos N).le).trans ?_
    have hn := period_pos N
    rw [mesh]
    field_simp
    linarith [Real.pi_pos]
  exact (PiLp.norm_apply_le _ _).trans he

theorem pointwise (hm : m ≠ 0) (i j : Fin 4) (x : Space) :
    Tendsto (fun N => low N i j m x) atTop (𝓝 (remainder i j m x)) := by
  have h := ((value_cont hm i j (sample x)).sub (coeff_cont hm i j x)).tendsto.comp mesh_limit
  refine h.congr' ?_
  filter_upwards [eventually_four,real_top.eventually (eventually_ge_atTop (4*‖x‖))] with N n hN
  have hx : ‖x‖ ≤ (N.val:ℝ)/4 := by change 4*‖x‖ ≤ N.val at hN; linarith
  rw [low,Set.indicator_of_mem (show x ∈ overlap N from ⟨Annulus.covered n hx,in_rect hx⟩)]
  rfl

end ChargeLimit.VectorLoop.MeshLimit
