import ChargeLimit.GasData

/-! One period-independent set of Laplace comparison constants for actual translated Wilson fibers. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Chart.Coordinates.Control.Zone (gain gain_pos)

theorem models (hc : IsCutoff c) :
    ∃ C : Constants, ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} (V : GaugeField N),
      linkSq chord V < δ → Nonempty (Model C (energy V) (amplitude c V)) := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  obtain ⟨Z⟩ := Control.zone T
  obtain ⟨M,hm,h⟩ := FreeHessian.tile_bound
  obtain ⟨a,B,ha,hb,H⟩ := FreeHessian.active_box hc
  let r := min 1 a
  have hr : 0 < r := lt_min one_pos ha
  have hg : 0 < gain (T:=T) := gain_pos
  let C : Constants := ⟨r,hr,min_le_left _ _,4*T.constant,
    mul_pos (by norm_num) T.constant_pos,6*M,by positivity,6*B,by positivity⟩
  refine ⟨C,min Z.radius (r^2 / gain (T:=T)),lt_min Z.radius_pos (div_pos (pow_pos hr _) hg),?_⟩
  intro N V hv
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hv
  have hv := Z.low h1
  have hx : ‖D.lift 0 (data V)‖ ≤ r :=
    lift_norm hr ((Z.lift_mass (classical D) h1).trans ((lt_div_iff₀' hg).mp h2).le)
  have he : Chart.field (D.lift 0 (data V)) = fill V (center V) :=
    (Fluctuation.identify T hv).symm
  refine ⟨⟨physical T hv,rfl,Fluctuation.amplitude_cont hc V,
    fun x => Laplace.pre_nn hc V _,Fluctuation.support T hv,?_,?_⟩⟩
  · intro u hu
    exact FreeHessian.phase_error h hm (physical T hv) he (hx.trans C.small) (hu.trans C.small)
  intro u hu
  have hg : C.r ≤ a := min_le_right _ _
  exact FreeHessian.amplitude_bound hc H hb he (hx.trans hg) (hu.trans hg)

end ChargeLimit.Saddle
