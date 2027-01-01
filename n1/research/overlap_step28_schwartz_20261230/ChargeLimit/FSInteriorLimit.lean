import ChargeLimit.FSInterior
import ChargeLimit.FSSample

/-! Pointwise limit in period units of the sampled physical correction and the outer part of the degree minus four term. -/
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

lemma hard_cont (hx : x ∈ openCube) (hn : 0 < ‖x‖) (i j : Fin 4) : ContinuousAt (hard i j) x := by
  have hu : ContinuousAt unitDir x := (continuousAt_id.norm.inv₀ hn.ne').smul continuousAt_id
  have h₁ (a : Fin 4) := (smooth_curvature (physical_zone hx hn a) i).comp
    (f:=fun y : Space => (2*Real.pi*‖y‖,unitDir y)) (by fun_prop)
  have h₂ (a : Fin 4) := (smooth_curvature
    (Infrared.base a (VectorLoop.unit_norm hn.ne')) i).comp
    (f:=fun y : Space => ((0:ℝ),unitDir y)) (by fun_prop)
  exact ((continuousAt_id.norm.inv₀ hn.ne').pow 4).mul
    (((h₁ j).sub (h₁ i)).sub ((h₂ j).sub (h₂ i)))

def edge (i j : Fin 4) (x : Space) :=
  if 1/4 < ‖x‖ then lead i j x else 0

def high (N : ℕ+) (i j : Fin 4) (x : Space) :=
  if (N.val:ℝ) • x ∈ boxes N then hard i j (snap N x) + edge i j x else 0

def boundPart (i j : Fin 4) := openCube.indicator (fun x => hard i j x + edge i j x)

lemma high_ae (i j : Fin 4) :
    ∀ᵐ x : Space ∂volume,
      Tendsto (fun N : ℕ+ => high N i j x) atTop (𝓝 (boundPart i j x)) := by
  filter_upwards [cube_ae,VectorLoop.ae_pos] with x hx hn
  rcases hx with hx|hx
  · rw [boundPart,Set.indicator_of_mem hx]
    have ht := ((hard_cont hx hn i j).tendsto.comp (snap_tends x)).add
      (tendsto_const_nhds (x:=edge i j x))
    refine ht.congr' ?_
    filter_upwards [open_eventually hx] with N hN
    exact (if_pos hN).symm
  have he : x ∉ openCube := fun h => hx (fun a => (h a).le)
  rw [boundPart,Set.indicator_of_notMem he]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [outside_eventually hx] with N hN
  exact (if_neg hN).symm

end ChargeLimit.FiniteScreen
