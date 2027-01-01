import TargetScheduleSuffix.Transport

/-! Reconstruction from the coupling after K steps, including the full overlap of admissible domains. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

def changeAt (t : ℝ) : ℝ :=
  (fit B t (up K (0 : Fin (n+1)))).re - A.x

def cover (h : ℝ) : Prop :=
  ∀ s : Fin (n+1),
    h + cost B (up K s) + ‖center B (up K s) - center A s‖ ≤ A.r s.val

theorem admits {t h : ℝ} (c : cover A B h) (ht : |t| ≤ h) (db : domain B t) :
    inside A (tail K (fit B t)) := by
  intro s
  have g := prefix_bound B db (up K s)
  have e : ‖(t : ℂ)‖ ≤ h := by simpa using ht
  let a := fit B t (up K s) - center B (up K s)
  have u : ‖a‖ ≤ cost B (up K s) + h := by
    have r := norm_add_le (a - (t : ℂ)) (t : ℂ)
    rw [sub_add_cancel] at r
    exact r.trans (add_le_add g e)
  change ‖fit B t (up K s) - center A s‖ ≤ A.r s.val
  calc
    _ = ‖a + (center B (up K s) - center A s)‖ := by dsimp [a]; rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add_left u _).trans (by
      linarith [c s]))

theorem along (r : Relates A B) {t : ℝ} (db : domain B t)
    (ok : inside A (tail K (fit B t))) (da : domain A (changeAt A B t)) :
    tail K (fit B t) = fit A (changeAt A B t) := by
  apply shooting A da ok _ (transferred A B r ok (fitted B db).1 (real_fit B db) (steps B db))
  rw [tail,changeAt,Complex.ofReal_sub,add_sub_cancel]
  exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (real_fit B db _))).symm

theorem terminal_eq (r : Relates A B) {t : ℝ} (db : domain B t)
    (ok : inside A (tail K (fit B t))) (da : domain A (changeAt A B t)) :
    terminal A (changeAt A B t) = terminal B t :=
  (congrFun (along A B r db ok da) (Fin.last n)).symm

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.changeAt
#print axioms TargetScheduleSuffix.cover
#print axioms TargetScheduleSuffix.admits
#print axioms TargetScheduleSuffix.along
#print axioms TargetScheduleSuffix.terminal_eq
