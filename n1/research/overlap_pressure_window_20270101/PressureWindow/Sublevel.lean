import PressureWindow.Endpoint

/-! Under the original energy sign the criterion uses only finite partition functions. The endpoint is kept even when no one positive tolerance and cutoff attain the limiting area. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def AreaTest (S : Disk F) (d : ℕ) (C η : ℝ) : Prop :=
  ∀ b < η, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Region S d C b ε i N

theorem from_region {i N : ℕ} {ε b : ℝ} (f : Region S d C b ε i N) :
    Band F d C (Real.exp (-(ε*vol S d i))) b i N := by
  obtain ⟨E,m,a,p,k⟩ := f
  refine ⟨E,m,a,p,fun x hx => ?_⟩
  rw [Real.exp_neg]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (k x hx)

theorem test_of_area (lat : Lattices F j l) (hd : 0 < d) (width : F.lo+4*C ≤ F.hi)
    (g : EnergyNonneg S) (a : AreaTest S d C η) : Test S d C η := by
  intro B ε k
  let t (i : ℕ) := Real.exp (-(ε*vol S d i))
  have s := sign_of_original (u := t) hd width g (fun i => Real.exp_pos _) B ε k
  filter_upwards [s,a (η-ε) (sub_lt_self _ k) ε k] with i u f
  have v : 0 < vol S d i := zero_lt_one.trans_le (volume_ge_one lat S _)
  refine ⟨t i,Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos k v).le),
    ?_,u,f.mono fun _ => from_region⟩
  unfold t
  rw [Real.log_exp,neg_neg,mul_div_cancel_right₀ _ v.ne']

theorem area_of_test (lat : Lattices F j l) (hd : 0 < d) (size : PartitionSize S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : Test S d C η) : AreaTest S d C η := by
  intro b l ε p
  obtain ⟨u,wt,_,t⟩ := covers_of_test lat hd size hc width h
  obtain ⟨b',bb',k⟩ := exists_between l
  let J := window F C
  haveI : IsFiniteMeasure (volume.restrict J) := by unfold J window; infer_instance
  let δ := (b'-b) / (volume.real J + 1)
  have e : 0 < δ := div_pos (sub_pos.mpr bb') (by positivity)
  have z : δ * (volume.real J + 1) = b'-b := div_mul_cancel₀ _ (by positivity)
  filter_upwards [t b' k,uniform_off lat hd wt p e] with i m o
  filter_upwards [m] with N w
  let E := {x | x ∈ J ∧ ZP F x (i*d) N ≤ Real.exp (ε * vol S d i) * ZA F x (i*d) N}
  have c : MeasurableSet E := (sublevel_closed size hc width _ _ _).measurableSet
  have q : E ⊆ J := fun _ hx => hx.1
  refine ⟨E,c,q,?_,fun _ hx => hx.2⟩
  have y := mass_on (I := J) measurableSet_Icc c q
    (part_int size hc width (wt.pos i) (i*d) N) e
    (fun x _ => (part_bounds F (wt.pos i) _ _ x).2.le)
    (fun x hx m => o N x (lt_of_not_ge fun r => m ⟨hx,r⟩))
  linarith [w.trans y]

theorem area_iff (lat : Lattices F j l) (hd : 0 < d) (size : PartitionSize S)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (g : EnergyNonneg S) :
    Test S d C η ↔ AreaTest S d C η :=
  ⟨area_of_test lat hd size hc width, test_of_area lat hd width g⟩

end PressureWindow

#print axioms PressureWindow.from_region
#print axioms PressureWindow.test_of_area
#print axioms PressureWindow.area_of_test
#print axioms PressureWindow.area_iff
