import PressureRatio.Common

/-! Recurrent visibility and deficit control on the very same period subsequence, after the common Montel extraction. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

open Recon.Family

variable {D P : Limits}

theorem diagonal_average (g : Input X u) (s : Simultaneous X u c D P) (hc : StrictMono c) (i : ℕ) :
    IntegrableOn (fun x => 1-share (D i) (P i) i x) (coreWindow X) ∧
    Tendsto (fun n => ∫ x in coreWindow X, 1-(panel X u).rat i (c n) x)
      atTop (𝓝 (∫ x in coreWindow X, 1-share (D i) (P i) i x)) :=
  average (fixed_frame g.raw g.high (g.wt.pos i) (g.wt.small i)) (at_row g i) (s i) hc i

theorem recurrent (g : Input X u) (v : detected (panel X u))
    (s : Simultaneous X u c D P) (hc : StrictMono c)
    {Q : ℝ → Prop} (good : ∀ᵐ x ∂volume.restrict (coreWindow X), Q x)
    {q : ℕ → ℕ} (hq : StrictMono q) :
    ∃ x, Q x ∧ ∃ δ > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ B : ℝ,
      ∀ n, δ < 1-share (D (q (t n))) (P (q (t n))) (q (t n)) x ∧
        deficit X (D (q (t n))) (q (t n)) x ≤ B := by
  let I := coreWindow X
  letI : IsFiniteMeasure (volume.restrict I) := by unfold I coreWindow; infer_instance
  obtain ⟨θ,p,L,b,h⟩ := moment g
  obtain ⟨η,e,m⟩ := v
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
  obtain ⟨x,qx,δ,k,t,j,w⟩ := cross good ENNReal.toReal_nonneg e
    (fun n => (diagonal_average g s hc (q n)).1) (fun n => (hw n).1) bound on_avg (fun n => (hw n).2)
  refine ⟨x,qx,δ,k,t,j,Real.log (1/δ)/θ,fun n => ⟨(w n).1,?_⟩⟩
  have a := (Real.lt_log_iff_exp_lt (by positivity : 0 < 1/δ)).mpr (w n).2
  exact (le_div_iff₀ p).mpr (by rw [mul_comm]; exact a.le)

end PressureRatio

#print axioms PressureRatio.diagonal_average
#print axioms PressureRatio.recurrent
