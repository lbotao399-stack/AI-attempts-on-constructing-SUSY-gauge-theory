import PressureWindow.Tests

/-! A fractional mean and a ratio sublevel on the same bare coupling interval control each other. The loss can be made arbitrarily small by changing the weight. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem from_band (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {i N : ℕ} {δ t b : ℝ} (a : 0 < δ) (p : 0 < t) (f : Band F d C t b i N) :
    b / (1+δ) ≤ ∫ x in window F C, part F (δ*t) (i*d) N x := by
  obtain ⟨E,m,sub,l,w⟩ := f
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  have k := mul_pos a p
  have g := part_int size hc width k (i*d) N
  have ci : IntegrableOn (fun _ => 1/(1+δ)) (window F C) := integrable_const _
  have z (x : ℝ) (hx : x ∈ E) : 1/(1+δ) ≤ part F (δ*t) (i*d) N x := by
    have den := add_pos (ZA_eq F x (i*d) N).1 (mul_pos k (magnetic_pos F x (i*d) N))
    exact (div_le_div_iff₀ (by positivity) den).mpr (by
      linarith [mul_le_mul_of_nonneg_left (w x hx) a.le])
  have h := setIntegral_mono_on (ci.mono_set sub) (g.mono_set sub) m z
  rw [setIntegral_const,smul_eq_mul,mul_one_div] at h
  exact (div_le_div_of_nonneg_right l (by positivity)).trans
    (h.trans (setIntegral_mono_set g
      (.of_forall fun x => (part_bounds F k _ _ x).1.le) (.of_forall fun _ => @sub _)))

theorem to_band (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {i N : ℕ} {δ t b : ℝ} (a : 0 < δ) (p : 0 < t)
    (f : b ≤ ∫ x in window F C, part F t (i*d) N x) :
    Band F d C (δ*t) (b-volume.real (window F C)*δ) i N := by
  let E := {x | x ∈ window F C ∧ ZP F x (i*d) N ≤ (δ*t)⁻¹ * ZA F x (i*d) N}
  have m : MeasurableSet E := (sublevel_closed size hc width _ _ _).measurableSet
  have r : E ⊆ window F C := fun _ h => h.1
  have h := mul_pos a p
  refine ⟨E,m,r,?_,fun x e => (le_inv_mul_iff₀ h).mp e.2⟩
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  have u := mass_on (I := window F C) measurableSet_Icc m r (part_int size hc width p (i*d) N)
    a (fun x _ => (part_bounds F p _ _ x).2.le) (by
      intro x hx ne
      have w : ZA F x (i*d) N < (δ*t) * ZP F x (i*d) N :=
        lt_of_not_ge fun g => ne ⟨hx,(le_inv_mul_iff₀ h).mpr g⟩
      have b := (ZA_eq F x (i*d) N).1
      exact (div_le_iff₀ (add_pos b (mul_pos p (magnetic_pos F x (i*d) N)))).mpr (by
        linarith [mul_pos a b]))
  linarith

end PressureWindow

#print axioms PressureWindow.from_band
#print axioms PressureWindow.to_band
