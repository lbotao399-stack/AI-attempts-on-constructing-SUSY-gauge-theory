import ChargeLimit.LaplaceTube

/-! Extrinsic sup balls in a product of special unitary groups. No local Lie coordinates are required. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

abbrev Ambient (E : Type) := E → Force.Two

def point (F : Links E) : Ambient E := fun e => (F e).val

lemma point_cont (E : Type) [Fintype E] : Continuous (point (E:=E)) :=
  continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)

def cap (F : Links E) (r : ℝ) := point ⁻¹' ball (point F) r

lemma cap_measurable (F : Links E) (r : ℝ) : MeasurableSet (cap F r) :=
  (isOpen_ball.preimage (point_cont E)).measurableSet

lemma mem_cap (hr : 0 < r) : G ∈ cap F r ↔ ∀ e, ‖(G e).val - (F e).val‖ < r := by
  rw [cap,mem_preimage,mem_ball,dist_pi_lt_iff hr]
  simp only [point,dist_eq_norm]

lemma cap_one (hr : 0 < r) : G ∈ cap 1 r ↔ ∀ e, chord (G e) < r := mem_cap hr

lemma move (g h : SU2) : ‖g.val*h.val - g.val‖ = chord h := by
  rw [← mul_sub_one]
  exact CStarRing.norm_mem_unitary_mul _ (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1

theorem mass (F : Links E) (hr : 0 < r) :
    law E (cap F r) = law E (cap 1 r) := by
  rw [← (Haar.left F).measure_preimage (cap_measurable F r).nullMeasurableSet]
  refine congrArg (fun S : Set (Links E) => law E S) ?_
  apply Set.ext
  intro G
  rw [mem_preimage,mem_cap hr,cap_one hr]
  exact forall_congr' fun e => by
    change ‖(F e).val * (G e).val - (F e).val‖ < r ↔ _
    rw [move]

lemma off_center (y : Ambient E) (hr : 0 < r) :
    law E (point ⁻¹' ball y r) ≤ law E (cap 1 (2*r)) := by
  rcases (point ⁻¹' ball y r).eq_empty_or_nonempty with h|⟨G,hG⟩
  · simp [h]
  rw [← mass G (by positivity : 0 < 2*r)]
  refine measure_mono (fun F hF => ?_)
  change dist (point F) (point G) < 2*r
  rw [two_mul]
  exact (dist_triangle _ y _).trans_lt
    (add_lt_add (mem_ball.mp hF) ((dist_comm _ _).trans_lt (mem_ball.mp hG)))

end ChargeLimit.Laplace
