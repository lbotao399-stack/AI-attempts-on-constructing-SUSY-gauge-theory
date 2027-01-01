import ChargeLimit.ConditionalLeaf
import ChargeLimit.ConditionalFactor
import ChargeLimit.ConditionalReal

/-! Joint complex response for the physical clover, including the real paper coefficient. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Whitney (Sites)
variable (x : Sites N) (i j : Fin 4) (a : Fin 3)

lemma physical_cont :
    Continuous (fun U : GaugeField (N*2) => Adapter.physical U x i j a) := by
  have h := (clover_smooth x i j a).continuous.comp (Laplace.point_cont _)
  simp only [Function.comp_def,clover_eq] at h
  exact continuous_const.mul h

theorem physical_read (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Reads c P (fun _ U => Adapter.physical U x i j a) (Tree.field A x i j a) := by
  have h (L : ℂ →L[ℝ] ℝ) := Reads.smooth_real hc
    (v:=fun U => L (Adapter.physical U x i j a))
    (L.continuous.comp (physical_cont x i j a)) (physical L x i j a hc hP k)
  have he := (h Complex.reCLM).add ((h Complex.imCLM).mul_const Complex.I)
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using he

theorem clover_read (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Reads c P (fun _ U => Clover.strength U x i j a) ((-1/2:ℂ) * Tree.field A x i j a) := by
  apply ((physical_read x i j a hc hP k).const_mul (-1/2)).congr
  intro β hb U _
  simp only [Adapter.physical]
  ring

end Model

end ChargeLimit.Thermal
