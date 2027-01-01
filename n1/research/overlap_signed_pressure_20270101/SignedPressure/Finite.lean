import SignedPressure.Lower
import PressureWindow.Five

/-! The signed pressure uses the physical ratio before integration. The common subtraction cancels pointwise on the actual interval. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def diff (S : Disk F) (d i N : ℕ) (x : ℝ) :=
  Real.log (ZP F x (i*d) N / ZA F x (i*d) N) / vol S d i

def Mean (S : Disk F) (d : ℕ) (C : ℝ) : Prop :=
  Vanishes (fun i N => ∫ x in window F C, diff S d i N x)

def Absolute (S : Disk F) (d : ℕ) (C : ℝ) : Prop :=
  Vanishes (fun i N => ∫ x in window F C, |diff S d i N x|)

def Anchored (S : Disk F) (d : ℕ) (C : ℝ) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, Priced (restrictDisk hc width S) d A i N

theorem ratio_eq (S : Disk F) {x : ℝ} (h : x ∈ F.I) (i N : ℕ) :
    ZP F x i N / ZA F x i N = ‖S.FP i N x‖ / ‖S.F i N x‖ := by
  rw [norm_FP h,norm_F h,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem diff_eq (S : Disk F) {x : ℝ} (h : x ∈ F.I) (d i N : ℕ) :
    diff S d i N x =
      Real.log ‖S.FP (i*d) N x‖ / vol S d i - Real.log ‖S.F (i*d) N x‖ / vol S d i := by
  rw [diff,ratio_eq S h,Real.log_div (norm_pos_P h _ _).ne' (norm_pos_A h _ _).ne',sub_div]

theorem diff_cont (a : PartitionSize S) (d i N : ℕ) : ContinuousOn (diff S d i N) F.I := by
  obtain ⟨_,b⟩ := a
  obtain ⟨r,t,_⟩ := b (i*d) N
  have c := (t.continuousOn.comp Complex.continuous_ofReal.continuousOn (VacuumShare.inside S)).norm
  have u := (r.continuousOn.comp Complex.continuous_ofReal.continuousOn (VacuumShare.inside S)).norm
  exact (((c.log (fun x hx => (norm_pos_P (S := S) hx _ _).ne')).div_const (vol S d i)).sub
    ((u.log (fun x hx => (norm_pos_A (S := S) hx _ _).ne')).div_const _)).congr
    (fun _ hx => diff_eq S hx _ _ _)

theorem diff_int (a : PartitionSize S) (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (d i N : ℕ) :
    IntegrableOn (diff S d i N) (window F C) :=
  ((diff_cont a d i N).mono (window_sub hc width)).integrableOn_Icc

end SignedPressure

#print axioms SignedPressure.ratio_eq
#print axioms SignedPressure.diff_eq
#print axioms SignedPressure.diff_cont
#print axioms SignedPressure.diff_int
