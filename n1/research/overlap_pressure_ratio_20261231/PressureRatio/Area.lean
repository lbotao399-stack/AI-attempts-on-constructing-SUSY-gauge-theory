import PressureRatio.Slow

/-! A statement in terms of actual finite vacua only. A positive area works for all positive tolerances, the measurable subset itself may change at each period and cutoff. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

def Region (S : Disk F) (d : ℕ) (C η ε : ℝ) (i N : ℕ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ window F C ∧ η ≤ volume.real E ∧
    ∀ x ∈ E, ZP F x (i*d) N ≤ Real.exp (ε * vol S d i) * ZA F x (i*d) N

def Sublevel (S : Disk F) (d : ℕ) (C : ℝ) : Prop :=
  ∃ η > 0, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Region S d C η ε i N

theorem half_area (size : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    {η ε : ℝ} {i N : ℕ} (h : Region S d C η ε i N) :
    η/2 ≤ ∫ x in window F C, part F (Real.exp (-(ε*vol S d i))) (i*d) N x := by
  obtain ⟨E,m,b,l,e⟩ := h
  let v := Real.exp (-(ε*vol S d i))
  have vp : 0 < v := Real.exp_pos _
  have a := part_int size hc width vp (i*d) N
  haveI : IsFiniteMeasure (volume.restrict (window F C)) := by unfold window; infer_instance
  have ci : IntegrableOn (fun _ => (1/2 : ℝ)) (window F C) := integrable_const _
  have lb (x : ℝ) (hx : x ∈ E) : 1/2 ≤ part F v (i*d) N x := by
    have upper := mul_le_mul_of_nonneg_left (e x hx) vp.le
    rw [← mul_assoc, show v * Real.exp (ε*vol S d i) = 1 by
      unfold v;rw [← Real.exp_add,neg_add_cancel, Real.exp_zero],one_mul] at upper
    have pp := add_pos (ZA_eq F x (i*d) N).1 (mul_pos vp (magnetic_pos F x (i*d) N))
    exact (le_div_iff₀ pp).mpr (by linarith)
  have k := setIntegral_mono_on (ci.mono_set b) (a.mono_set b) m lb
  rw [setIntegral_const,smul_eq_mul] at k
  exact (show η/2 ≤ volume.real E * (1/2:ℝ) by linarith).trans
    (k.trans (setIntegral_mono_set a (.of_forall fun x => (part_bounds F vp _ _ x).1.le)
      (.of_forall fun _ => @b _)))

theorem of_sublevel (lat : Lattices F j l) (size : PartitionSize S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : Sublevel S d C) :
    ∃ u, Comparison S d C u := by
  obtain ⟨η,k,p⟩ := h
  obtain ⟨a,pa,ta,s⟩ := slow (fun ε i => ∀ᶠ N in atTop, Region S d C η ε i N) p
  refine ⟨_,light_exp (V := vol S d) (fun i => zero_lt_one.trans_le (volume_ge_one lat S _))
    pa ta,η/2,half_pos k,?_⟩
  filter_upwards [s] with i si
  filter_upwards [si] with N hN
  exact half_area size hc width hN

end PressureRatio

#print axioms PressureRatio.half_area
#print axioms PressureRatio.of_sublevel
