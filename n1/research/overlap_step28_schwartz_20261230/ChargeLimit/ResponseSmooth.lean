import ChargeLimit.ResponseChart

/-! The actual one-step potentials in full coarse coordinates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

open scoped ContDiff
open Chart.Coordinates (data)
open LocalHaar (Env entry)
open Thermal.Model (Fields)
open ThermalJet (Regular Moving Expansion changeLog)
variable {P : ℝ → GaugeField N} {A : Tree.Links N}

open Asymptotic.Gaussian (matrix determinant Axis basis)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ψ : X → GaugeField N} {a : X}

open Chart (hessian diag line)
open Thermal.Vacuum (logPf)
open Chart.Coordinates (parametrize ambient)

def gaugePotential (c : SU2 → ℝ) (A : Tree.Links N) := gaugeLoop c (coarse A)

def signedPotential (c : SU2 → ℝ) (A : Tree.Links N) := signedLoop c (coarse A)

lemma rooted_coarse (hc : IsCutoff c) (N : ℕ+) : Rooted (coarse (N:=N)) 0 := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  intro e
  have hh := L.smooth_lift L.zero_le (A:=(0:Tree.Links N)) (by simpa using L.margin_pos)
  have he : ContDiffAt ℝ ∞ (fun A a => L.lift 0 A (e,a)) 0 :=
    contDiffAt_pi.mpr fun a => (contDiff_apply ℝ _ (e,a)).contDiffAt.comp 0 hh
  apply ((Bounds.links_all ∞).contDiffAt.comp 0 he).congr_of_eventuallyEq
  filter_upwards [range_coarse T N,readback N] with A ha hb
  rw [identify T ha.1,Chart.Coordinates.Control.point,hb]
  rfl

lemma gauge_smooth (hc : IsCutoff c) (N : ℕ+) :
    ContDiffAt ℝ 2 (gaugePotential (N:=N) c) 0 :=
  ((rooted_coarse hc N).loop hc (coarse_zero _)).of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))

lemma signed_smooth (hc : IsCutoff c) (N : ℕ+) :
    ContDiffAt ℝ 2 (signedPotential (N:=N) c) 0 := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have hp : ContDiffAt ℝ 2 (Thermal.Vacuum.potential (opposite N))
      (Laplace.point (coarse (0:Tree.Links N))) := by
    rw [coarse_zero]
    exact Thermal.Vacuum.regularity _ 2
  have hh : ContDiffAt ℝ 2 (fun A : Tree.Links N => Laplace.point (coarse A)) 0 :=
    (coarse_point N).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  apply ((gauge_smooth hc N).sub (hp.comp 0 hh)).congr_of_eventuallyEq
  filter_upwards [range_coarse T N] with A ha
  have hr := Thermal.Signed.supported hc (positive T ha.1 0).ne'
  simp only [signedPotential,signedLoop,pf,gaugePotential,Function.comp_apply,
    Thermal.Vacuum.potential,Thermal.Vacuum.factor_value _ hr]

end ChargeLimit.Fluctuation
