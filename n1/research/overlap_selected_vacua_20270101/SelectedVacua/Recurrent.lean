import SelectedVacua.Area
import PressureRatio.Crossing

/-! The recurrence step of PressureRatio.Crossing with the full integral bound as a lower bound for the measure of the chosen set. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio
variable {X : Model} {u : ℕ → ℝ} {c : ℕ → ℕ} {η : ℝ}
open Recon.Family
variable {D P : Limits}

def PanelFloor (Y : Model) (η : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    η ≤ ∫ x in coreWindow Y, 1 - Y.rat i N x

theorem recurrent_set (g : Input X u) (m : PanelFloor (panel X u) η)
    (s : Simultaneous X u c D P) (hc : StrictMono c)
    {Q : ℝ → Prop} (good : ∀ᵐ x ∂volume.restrict (coreWindow X), Q x)
    {q : ℕ → ℕ} (hq : StrictMono q) :
    ∃ E : Set ℝ, MeasurableSet E ∧ η ≤ (volume.restrict (coreWindow X)).real E ∧
      ∀ x ∈ E, Q x ∧ ∃ δ > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ B : ℝ,
      ∀ n, δ < 1-share (D (q (t n))) (P (q (t n))) (q (t n)) x ∧
        deficit X (D (q (t n))) (q (t n)) x ≤ B := by
  let I := coreWindow X
  letI : IsFiniteMeasure (volume.restrict I) := by unfold I coreWindow; infer_instance
  obtain ⟨θ,p,L,b,h⟩ := moment g
  let f (n : ℕ) (x : ℝ) := 1 - share (D (q n)) (P (q n)) (q n) x
  let fee (n : ℕ) (x : ℝ) := Real.exp (θ * deficit X (D (q n)) (q n) x)
  have sub : I ⊆ Icc X.lo X.hi :=
    Icc_subset_Icc (le_add_of_nonneg_right g.raw.C₁.le) (sub_le_self _ g.raw.C₁.le)
  have hw (n : ℕ) : IntegrableOn (fee n) I ∧ (∫ x in I, fee n x) ≤ L.toReal := by
    obtain ⟨a,w⟩ := expense g b h (q n) (s (q n))
    exact ⟨a.mono_set sub,(setIntegral_mono_set a
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall fun _ => @sub _)).trans w⟩
  have on_avg : ∀ᶠ n in atTop, η ≤ ∫ x in I, f n x := by
    filter_upwards [hq.tendsto_atTop.eventually m] with n hn
    exact ge_of_tendsto (diagonal_average g s hc (q n)).2 (hc.tendsto_atTop.eventually hn)
  have bound (n : ℕ) : ∀ᵐ x ∂volume.restrict I, f n x ≤ 1 ∧ 0 ≤ fee n x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (seen g s hc (q n))] with x hx
    exact ⟨sub_le_self _ hx.2.pos.le,(Real.exp_pos _).le⟩
  obtain ⟨E,me,le,ok⟩ := area (f := f) (h := fee) good ENNReal.toReal_nonneg
    (fun n => (diagonal_average g s hc (q n)).1) (fun n => (hw n).1) bound on_avg (fun n => (hw n).2)
  refine ⟨E,me,le,?_⟩
  intro x hx
  obtain ⟨qx,δ,k,t,j,w⟩ := ok x hx
  refine ⟨qx,δ,k,t,j,Real.log (1/δ)/θ,fun n => ⟨(w n).1,?_⟩⟩
  have a := (Real.lt_log_iff_exp_lt (by positivity : 0 < 1/δ)).mpr (w n).2
  exact (le_div_iff₀ p).mpr (by rw [mul_comm]; exact a.le)

end SelectedVacua

#print axioms SelectedVacua.recurrent_set
