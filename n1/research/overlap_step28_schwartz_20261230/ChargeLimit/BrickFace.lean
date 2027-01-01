import ChargeLimit.BrickTaylor

/-! Derivatives up to order four are bounded on a single twelve-dimensional plaquette, independently of volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)

def cell (z : Box) := Force.energy (Chart.loop z)
def localH (z : Box) := hessian cell z

lemma smooth_cell : ContDiff ℝ ∞ cell := by
  have he : cell = fun z => FreeHessian.localEnergy (z,0) := by
    funext z
    simp [cell,FreeHessian.localEnergy,Chart.loop]
  rw [he]
  exact FreeHessian.local_smooth.comp (contDiff_id.prodMk contDiff_const)

lemma smooth_local : ContDiff ℝ ∞ localH := diff (diff smooth_cell)

structure TileBound (M : ℝ) : Prop where
  one : 1 ≤ M
  first : ∀ z : Box, ‖z‖ ≤ 1 → ‖localH z - localH 0‖ ≤ M * ‖z‖
  second : ∀ z : Box, ‖z‖ ≤ 1 →
    ‖localH z - localH 0 - fderiv ℝ localH 0 z‖ ≤ M * ‖z‖^2

lemma bounded_remainder {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (h : ContDiff ℝ ∞ g) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ z, ‖z‖ ≤ 1 → ‖g z - g 0‖ ≤ M * ‖z‖) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖g z - g 0 - fderiv ℝ g 0 z‖ ≤ M * ‖z‖^2 := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (diff h).continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (diff (diff h)).continuous.continuousOn
  refine ⟨max 1 (max A B),le_max_left _ _,fun _ hz => growth h (fun z hh => ?_) hz,
    fun _ hz => remainder h (zero_le_one.trans (le_max_left _ _)) (fun z hh => ?_) hz⟩
  · exact (hA z (by simpa using hh)).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hB z (by simpa using hh)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem tile_bound : ∃ M, TileBound M := by
  obtain ⟨M,hM,hg,hr⟩ := bounded_remainder smooth_local
  exact ⟨M,hM,hg,hr⟩

lemma TileBound.pos (h : TileBound M) : 0 < M := zero_lt_one.trans_le h.one

lemma TileBound.change (h : TileBound M) {z : Box} (hz : ‖z‖ ≤ 1) (u v : Box) :
    |localH z u v - localH 0 u v| ≤ M * ‖z‖ * ‖u‖ * ‖v‖ :=
  (Chart.mixed (localH z - localH 0) u v).trans (by
    have hb := h.first z hz
    gcongr)

lemma TileBound.taylor (h : TileBound M) {z : Box} (hz : ‖z‖ ≤ 1) (u v : Box) :
    |localH z u v - localH 0 u v - fderiv ℝ localH 0 z u v| ≤ M * ‖z‖^2 * ‖u‖ * ‖v‖ :=
  (Chart.mixed (localH z - localH 0 - fderiv ℝ localH 0 z) u v).trans (by
    have hb := h.second z hz
    gcongr)

end ChargeLimit.BoxLaw
