import PressureDrift.Loop

/-! A set of fixed positive length contains a point of bounded price. Conversely the price cap can discard arbitrarily little length. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {G : ℝ → ℝ} {k M W ε : ℝ}

theorem bill (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (t : k ≤ 1)
    (a : Budget F.lo F.hi k M G) :
    IntegrableOn (fun x => max (G x) 0) (window F C) ∧
    (∫ x in window F C, max (G x) 0) ≤ M := by
  have sub := window_sub hc width
  have c := a.cont.mono sub
  refine ⟨(c.sup continuousOn_const).integrableOn_Icc,?_⟩
  have q : F.lo+C ≤ F.lo+4*C-C := by linarith
  have u : F.lo ≤ F.lo+C := by linarith
  have r : F.lo+4*C-C ≤ F.hi := by linarith
  have j := a.bound _ _ u q r _ (stretch_id t u r)
  rw [intervalIntegral.integral_of_le q,← integral_Icc_eq_integral_Ioc] at j
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc ?_)) j
  exact fun x hx => max_eq_left (a.pos x (sub hx))

theorem seed (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (t : k ≤ 1)
    (a : Budget F.lo F.hi k M G) (wp : 0 < W) (pay : M < η*W)
    {i N : ℕ} (u : Region S d C η ε i N) :
    Spot F W ε (F.lo+3*C) G (diff S d i N) := by
  obtain ⟨E,m,s,b,p⟩ := u
  obtain ⟨r,q⟩ := bill hc width t a
  haveI : IsFiniteMeasure (volume.restrict E) :=
    ⟨by simpa using (measure_mono s).trans_lt (measure_Icc_lt_top (μ := volume))⟩
  by_contra h
  have j : (∫ _ in E, W) ≤ ∫ x in E, max (G x) 0 := by
    apply setIntegral_mono_on (integrable_const _) (r.mono_set s) m
    intro x hx
    refine le_trans (le_of_not_ge fun gx => h ⟨x,window_sub hc width (s hx),by linarith [(s hx).2],
      gx,(diff_iff S).mpr (p x hx)⟩) (le_max_left ..)
  have e := j.trans ((setIntegral_mono_set r (.of_forall fun _ => le_max_right ..)
    (.of_forall fun _ => @s _)).trans q)
  rw [setIntegral_const,smul_eq_mul] at e
  exact not_le_of_gt pay ((mul_le_mul_of_nonneg_right b wp.le).trans e)

theorem discard (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (t : k ≤ 1)
    (a : Budget F.lo F.hi k M G) {δ : ℝ} (p : 0 < δ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ window F C ∧ 2*C-δ*M ≤ volume.real E ∧
      ∀ x ∈ E, G x ≤ 1/δ := by
  obtain ⟨r,q⟩ := bill hc width t a
  let E := {x | x ∈ window F C ∧ G x ≤ 1/δ}
  have b := a.cont.mono (window_sub hc width)
  have m : MeasurableSet E := (isClosed_Icc.isClosed_le b continuousOn_const).measurableSet
  have s : E ⊆ window F C := fun _ k => k.1
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  refine ⟨E,m,s,?_,fun x hx => hx.2⟩
  rw [← window_volume F hc]
  refine PressureWindow.price_bad measurableSet_Icc m s r q p (fun x => le_max_right _ _) ?_
  exact fun x hx out => (le_of_not_ge fun u => out ⟨hx,u⟩).trans (le_max_left ..)

end PressureDrift

#print axioms PressureDrift.bill
#print axioms PressureDrift.seed
#print axioms PressureDrift.discard
