import VacuumShare.Returns
import VacuumShare.Average

/-! After taking the cutoff limit, choose a point with both a recurrent A share and a recurrent deficit bound along the same prescribed period sequence. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon.Family

namespace VacuumShare

variable {X : Model} {D P : ℕ → ℕ → ℂ → ℂ} {c : ℕ → ℕ}

theorem crossing (g : Frame X) (u : RealData (sharePair X)) (v : detected (sharePair X))
    (s : PairLimit (sharePair X) c D P) (hc : StrictMono c)
    {Q : ℝ → Prop} (good : ∀ᵐ x ∂volume.restrict (coreWindow (sharePair X)), Q x)
    {q : ℕ → ℕ} (hq : StrictMono q) :
    ∃ x, Q x ∧ ∃ δ > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ B : ℝ,
      ∀ n, δ < 1-share D P (q (t n)) x ∧ deficit (sharePair X) D (q (t n)) x ≤ B := by
  let Y := sharePair X
  let I := coreWindow Y
  letI : IsFiniteMeasure (volume.restrict I) := by unfold I coreWindow; infer_instance
  obtain ⟨θ,p,L,b,h⟩ := real_moment u
  obtain ⟨η,e,m⟩ := v
  let f (n : ℕ) (x : ℝ) := 1 - share D P (q n) x
  let fee (n : ℕ) (x : ℝ) := Real.exp (θ * deficit Y D (q n) x)
  have hw (n : ℕ) : IntegrableOn (fee n) I ∧ (∫ x in I, fee n x) ≤ L.toReal := by
    obtain ⟨a,w⟩ := real_expense u s b h (q n)
    exact ⟨a.mono_set (real_core_sub u),(setIntegral_mono_set a
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall fun _ => @real_core_sub _ u _)).trans w⟩
  have measured : ∀ᶠ n in atTop, η ≤ ∫ x in I, f n x := by
    filter_upwards [hq.tendsto_atTop.eventually m] with n hn
    exact ge_of_tendsto (average g u s hc (q n)).2 (hc.tendsto_atTop.eventually hn)
  have bound (n : ℕ) : ∀ᵐ x ∂volume.restrict I, f n x ≤ 1 ∧ 0 ≤ fee n x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (real_core_sub u)
      (seen_ae u s hc (q n))] with x hx
    exact ⟨sub_le_self _ hx.2.pos.le,(Real.exp_pos _).le⟩
  obtain ⟨x,qx,δ,k,t,j,w⟩ := cross good ENNReal.toReal_nonneg e
    (fun n => (average g u s hc (q n)).1) (fun n => (hw n).1) bound measured (fun n => (hw n).2)
  refine ⟨x,qx,δ,k,t,j,Real.log (1/δ)/θ,fun n => ⟨(w n).1,?_⟩⟩
  have a := (Real.lt_log_iff_exp_lt (by positivity : 0 < 1/δ)).mpr (w n).2
  exact (le_div_iff₀ p).mpr (by rw [mul_comm]; exact a.le)

end VacuumShare

#print axioms VacuumShare.crossing
