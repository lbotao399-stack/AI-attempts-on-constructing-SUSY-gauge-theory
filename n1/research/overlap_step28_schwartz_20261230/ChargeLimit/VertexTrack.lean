import ChargeLimit.VertexLinear

/-! The moving rooted field and its velocity in fine real coordinates. -/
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

open Fluctuation (coarse in_range identify readback)
open Chart (encode)

def moving (A : Tree.Links N) (t : ℝ) := L.lift 0 (t • A)

@[simp] lemma moving_zero (A : Tree.Links N) : moving L A 0 = 0 := by
  rw [moving,zero_smul,L.lift_zero L.zero_le]

lemma velocity (A : Tree.Links N) :
    HasDerivAt (moving L A) (encode (Forest.optimum N A)) 0 := by
  have h : ‖(0:Tree.Links N)‖ < L.margin := by simpa using L.margin_pos
  have ha := ((L.smooth_lift L.zero_le h).differentiableAt (by simp)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const A
  have hg : HasFDerivAt (L.lift 0) (fderiv ℝ (L.lift 0) 0) ((0:ℝ) • A) := by rwa [zero_smul]
  rw [← L.tangent]
  exact hg.comp_hasDerivAt 0 ht

lemma realize (A : Tree.Links N) :
    ∀ᶠ t : ℝ in 𝓝 0, shifted (moving L A t) = energy (Tree.lift A t) := by
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have ht : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Continuous (fun t : ℝ => t • A) by fun_prop).tendsto 0
  filter_upwards [in_range T (Tree.lifted A),ht.eventually (readback N)] with t hv he
  apply shift_eq
  change Chart.Coordinates.data (Tree.lift (t • A) 1) = t • A at he
  rw [Gibbs.ray] at he
  rw [identify T hv.1,Chart.Coordinates.Control.point,he]
  rfl

end ChargeLimit.FreeHessian
