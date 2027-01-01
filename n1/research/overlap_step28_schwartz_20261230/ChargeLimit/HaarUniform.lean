import ChargeLimit.HaarCommon
import ChargeLimit.HaarCentral
import ChargeLimit.HaarCommonCore

/-! The exact product Haar law in ordered Pauli coordinates, with radii independent of the number of links. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

lemma cosines_cont (E : Type) [Fintype E] : Continuous (cosines (E:=E)) := by
  unfold cosines
  exact continuous_finsetProd _ fun i _ =>
    (Real.continuous_cos.comp ((continuous_apply 1).comp (continuous_apply i))).abs

lemma sandwich (h : ‖u‖ ≤ 1) :
    Real.exp (-Asymptotic.size u) ≤ cosines u ∧ cosines u ≤ 1 := by
  have hp := positive h
  exact ⟨(Real.exp_le_exp.mpr (log_bound h).1).trans_eq (Real.exp_log hp),
    (Real.log_nonpos_iff hp.le).mp (log_bound h).2⟩

structure Window where
  a : ℝ
  d : ℝ
  pos : 0 < a
  small : a ≤ 1
  core : 0 < d
  law_on : ∀ (E : Type) [Fintype E], ∃ J : ℝ, 0 < J ∧
    (∀ u ∈ closedBall (0:Space E) a, get (put u) = u) ∧
    ∀ (z : Links E) (f : Links E → ℝ), Continuous f →
      (∀ y, f (z*y) ≠ 0 → y ∈ closedBall (1:Links E) d) →
      (∫ g, f g ∂law E) = J *
        ∫ u in closedBall (0:Space E) a, cosines u * f (z * put u)

theorem uniform : Nonempty Window := by
  obtain ⟨a,ha,ha',h⟩ := common_regular
  obtain ⟨P,hP⟩ := h Unit
  obtain ⟨D⟩ := P.core
  refine ⟨⟨a,D.d,ha,ha',D.pos,?_⟩⟩
  intro E _
  obtain ⟨Q,hQ⟩ := h E
  obtain ⟨B,hB⟩ := transfer_core D Q (hQ.trans hP.symm)
  rw [← hQ,← hB]
  refine ⟨B.density 0,B.density_pos,Q.read,?_⟩
  intro z f hf hs
  have he := B.exact_density (f:=fun y => f (z*y)) (hf.comp (continuous_const.mul continuous_id)) hs
  simp_rw [factor] at he
  conv_lhs =>
    rw [← (Haar.left z).map_eq,integral_map (Haar.left z).measurable.aemeasurable
      hf.aestronglyMeasurable]
  exact he

end ChargeLimit.LocalHaar
