import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An ordered expansion with one common translation on two different functionals. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α : Type*}
/-- The prefix is left as given. The suffix is translated in place.
Only this one-letter identity will be used. -/
def Translation (F : List α → List α → ℂ) (e : α → ℂ) : Prop :=
  ∀ u p t, F u (p :: t) = F (u ++ [p]) t - e p * F u t

theorem Translation.difference {F G : List α → List α → ℂ} {e : α → ℂ}
    (hF : Translation F e) (hG : Translation G e) :
    Translation (fun u t => F u t - G u t) e := by
  intro u p t
  change F u (p :: t) - G u (p :: t) = _
  rw [hF, hG]
  ring

/-- Arbitrary ordered subwords suffice, including the empty one.
There is no bound on the prefix functionals separately. -/
theorem Translation.estimate {F : List α → List α → ℂ} {e : α → ℂ} (hF : Translation F e)
    {K η : ℝ} (hK : 0 ≤ K) (t u : List α)
    (h : ∀ s, s.Sublist t → ‖F (u ++ s) []‖ ≤ η) (he : ∀ p ∈ t, ‖e p‖ ≤ K) :
    ‖F u t‖ ≤ η * (1 + K) ^ t.length := by
  induction t generalizing u with
  | nil => simpa using h [] (List.Sublist.refl _)
  | cons p t ih =>
    have ht : ∀ q ∈ t, ‖e q‖ ≤ K := fun q hq => he q (List.mem_cons_of_mem _ hq)
    have keep := ih (u ++ [p]) (fun s hs => by simpa using h (p :: s) (hs.cons₂ p)) ht
    have drop := ih u (fun s hs => h s (hs.cons p)) ht
    rw [hF]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, List.length_cons, pow_succ]
    calc
      _ ≤ η * (1 + K) ^ t.length + K * (η * (1 + K) ^ t.length) :=
        add_le_add keep (mul_le_mul (he p (by simp)) drop (norm_nonneg _) hK)
      _ = _ := by ring

theorem Translation.gap {F G : List α → List α → ℂ} {e : α → ℂ}
    (hF : Translation F e) (hG : Translation G e) {K η : ℝ}
    (hK : 0 ≤ K) (hη : 0 < η) {k : ℕ} {t : List α} (hlen : t.length ≤ k)
    (h : ∀ s, s.Sublist t → ‖F s [] - G s []‖ ≤ η / (1 + K) ^ k)
    (he : ∀ p ∈ t, ‖e p‖ ≤ K) :
    ‖F [] t - G [] t‖ ≤ η := by
  have h1 : 1 ≤ 1 + K := by linarith
  have hk : 0 < (1 + K) ^ k := pow_pos (zero_lt_one.trans_le h1) _
  refine ((hF.difference hG).estimate hK t [] (fun s hs => h s hs) he).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hlen) (div_pos hη hk).le).trans
    (div_mul_cancel₀ η hk.ne').le

#print axioms MassLift.Translation
#print axioms MassLift.Translation.difference
#print axioms MassLift.Translation.estimate
#print axioms MassLift.Translation.gap

end MassLift
end
