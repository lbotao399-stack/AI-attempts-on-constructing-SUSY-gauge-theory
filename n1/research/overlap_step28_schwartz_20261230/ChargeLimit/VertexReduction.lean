import ChargeLimit.VertexTrack
import ChargeLimit.VertexStationary

/-! The determinant term depends only on the optimal linear fine lift, without a moving center. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open Fluctuation (shell traceTerm)
open Chart (encode)

theorem reduction (hc : IsCutoff c) (A : Tree.Links N) :
    shell (Tree.lift A) = LogDet.secondTrace (ray (encode (Forest.optimum N A))) 0 / 4 := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  let W (t : ℝ) := energy (Tree.lift A t)
  let X := encode (Forest.optimum N A)
  have h := SecondVariation.path (potential_smooth hc N) (stationary hc N)
    (moving_zero D A) (velocity D A)
  have he := realize D A
  have hv : Tendsto (ThermalJet.quotient (fun t => Real.log (determinant (W t)))) (𝓝[≠] 0)
      (𝓝 (diag potential 0 X / 2)) := by
    apply h.congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
    have hz := he.self_of_nhds
    rw [moving_zero] at hz
    simp only [ThermalJet.quotient,potential,W,ht,hz]
  have hm := Fluctuation.rooted_path hc (Fluctuation.lifted_path A) (Tree.lifted A)
  have hp : 0 < determinant (W 0) :=
    Fluctuation.positive_det T (Fluctuation.in_range T (Tree.lifted A)).self_of_nhds.1
  have hd := LogDet.value ((hm.det.log hp.ne').of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))) hv
  rw [ray_log hc,trace_as_matrix,Fluctuation.trace_identity (M:=W) hm.matrix_smooth hp] at hd
  change traceTerm W / 4 = LogDet.secondTrace (ray X) 0 / 4
  linarith only [hd]

end ChargeLimit.FreeHessian
