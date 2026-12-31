import TrialShift.Record

/-! Constant drift in the original trial and fit types. This example makes no assertion about a gauge integral. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

namespace Test

def fit (n : ℕ) (D : ℝ) : OriginalFit n where
  x := 100
  m := fun _ => -(D:ℂ)
  r := fun _ => 64
  d := fun _ => 0
  delta := fun _ _ => 0
  pos := by intro; norm_num
  mono := fun _ _ _ => le_rfl
  nonnegD := fun _ => le_rfl
  step := by intro; simp
  sum := by intro; simp
  bound := by intros; simp
  hol := by
    intros
    exact (differentiable_const (0:ℂ)).diffContOnCl

def walk (n : ℕ) : TrialSource n Unit where
  startup _ := ()
  reset _ _ _ := ⟨(),0⟩

theorem correction (v : Trial n) (j : ℕ) : (walk n).delta v j = 0 := by
  simp [TrialSource.delta, walk]

theorem centered (D : ℝ) (s : Fin (n+1)) :
    (fit n D).c s = 100 + (s.val:ℂ)*D := by
  simp [OriginalFit.c,centers,fit]

def base (n : ℕ) (D : ℝ) : Sample n where
  State := Unit
  fit := fit n D
  source := walk n
  match_on := fun j _ v _ => (correction v j).symm
  trial := (fit n D).c
  within_box := by
    intro s
    simpa only [sub_self, norm_zero] using (fit n D).pos s.val |>.le

theorem at_top (n : ℕ) (D t : ℝ) :
    (base n D).value t = 100 + n*D + t := by
  change top (push (fit n D) (walk n) t (fit n D).c) = _
  simp [top,push,phi,correction,centered]

theorem error (n : ℕ) (D t : ℝ) : (base n D).residual t = |t| := by
  change ‖push (fit n D) (walk n) t (fit n D).c - (fit n D).c‖ = _
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr
    intro s
    simp [push,phi,correction]
  · have a := norm_le_pi_norm (push (fit n D) (walk n) t (fit n D).c - (fit n D).c) 0
    simpa only [Pi.sub_apply, push, phi, correction, Finset.sum_const_zero, add_zero,
      add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using a

theorem solved_value (n : ℕ) (D t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) :
    solved (fit n D) t (Fin.last n) = ((100+n*D+t:ℝ):ℂ) := by
  have h : ‖(t:ℂ)‖ ≤ (fit n D).r 0/8 := by
    change _ ≤ 64/8
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith [ht.2]
  have e := congrFun (solved_spec (fit n D) t h).2 (Fin.last n)
  rw [← e]
  simp only [phi,centered,Fin.val_last]
  simp [fit]

end Test
end TrialShift

#print axioms TrialShift.Test.correction
#print axioms TrialShift.Test.centered
#print axioms TrialShift.Test.at_top
#print axioms TrialShift.Test.error
#print axioms TrialShift.Test.solved_value
