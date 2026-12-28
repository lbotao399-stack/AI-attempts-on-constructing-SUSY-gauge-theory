import XuGap.DenseInverse

/-!
# Integer energy powers in the domain argument of Xu D.2

Let N be one plus the nonnegative energy. An order-one bound for
every iterated commutator already suffices for the resolvent argument.
-/
noncomputable section
namespace XuGap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {N T : Module.End ℂ E}

def ep (N : Module.End ℂ E) (m : ℕ) (x : E) := ‖(N ^ m) x‖

theorem ep_zero (N : Module.End ℂ E) (x : E) : ep N 0 x = ‖x‖ := by
  simp [ep]

theorem ep_succ (N : Module.End ℂ E) (m : ℕ) (x : E) :
    ep N (m+1) x = ep N m (N x) := by rw [ep,pow_succ,Module.End.mul_apply]; rfl

theorem ep_mono (hn : ∀ x, ‖x‖ ≤ ‖N x‖) {k m : ℕ} (hm : k ≤ m) (x : E) :
    ep N k x ≤ ep N m x := by
  apply monotone_nat_of_le_succ (f := fun j => ep N j x) _ hm
  intro i
  simp only [ep,pow_succ',Module.End.mul_apply]
  exact hn _

theorem ep_includes (hn : ∀ x, ‖x‖ ≤ ‖N x‖) (m : ℕ) (x : E) :
    ‖x‖ ≤ ep N m x := (ep_zero N x).symm.le.trans (ep_mono hn (Nat.zero_le _) x)

theorem ep_commute {P : Module.End ℂ E} (hc : Commute N P)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (m : ℕ) (x : E) :
    ep N m (P x) ≤ ep N m x := by
  rw [ep,← Module.End.mul_apply,(hc.pow_left m).eq,Module.End.mul_apply]
  exact hp _

structure TimeRegular (N T : Module.End ℂ E) where
  tower : ℕ → Module.End ℂ E
  base : tower 0 = T
  next : ∀ k x, N (tower k x) = tower k (N x) + tower (k+1) x
  estimate : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖tower k x‖ ≤ C * ‖N x‖

variable (a : TimeRegular N T)

theorem TimeRegular.bound (m k : ℕ) (hn : ∀ x, ‖x‖ ≤ ‖N x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ep N m (a.tower k x) ≤ C * ep N (m+1) x := by
  induction m generalizing k with
  | zero =>
    simpa only [ep_zero,ep_succ] using a.estimate k
  | succ m ih =>
    obtain ⟨A,ha,ea⟩ := ih k
    obtain ⟨B,hb,eb⟩ := ih (k+1)
    refine ⟨A+B,add_nonneg ha hb,fun x => ?_⟩
    rw [ep_succ,a.next,add_mul]
    have hA : ep N m (a.tower k (N x)) ≤ A * ep N (m+1+1) x := by
      rw [ep_succ N (m+1)]
      exact ea _
    have hB := (eb x).trans (mul_le_mul_of_nonneg_left
      (ep_mono hn (Nat.le_succ _) _) hb)
    rw [ep,map_add]
    exact (norm_add_le _ _).trans (add_le_add hA hB)

theorem TimeRegular.commutator (m k : ℕ) (hn : ∀ x, ‖x‖ ≤ ‖N x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(N^m) (a.tower k x) - a.tower k ((N^m) x)‖ ≤ C * ep N m x := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ m ih =>
    obtain ⟨A,ha,ea⟩ := ih
    obtain ⟨B,hb,eb⟩ := a.bound m (k+1) hn
    refine ⟨A+B,add_nonneg ha hb,fun x => ?_⟩
    rw [pow_succ,Module.End.mul_apply,Module.End.mul_apply,a.next,map_add,
      add_sub_right_comm,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (eb x))
    rw [ep_succ]
    exact ea _

include a in
theorem TimeRegular.first (m : ℕ) (hn : ∀ x, ‖x‖ ≤ ‖N x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ep N m (T x) ≤ C * ep N (m+1) x := by
  simpa only [a.base] using a.bound m 0 hn

include a in
theorem TimeRegular.error (m : ℕ) (hn : ∀ x, ‖x‖ ≤ ‖N x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(N^m) (T x) - T ((N^m) x)‖ ≤ C * ep N m x := by
  simpa only [a.base] using a.commutator m 0 hn

#print axioms XuGap.ep_zero
#print axioms XuGap.ep_succ
#print axioms XuGap.ep_mono
#print axioms XuGap.ep_includes
#print axioms XuGap.ep_commute
#print axioms XuGap.TimeRegular.bound
#print axioms XuGap.TimeRegular.commutator
#print axioms XuGap.TimeRegular.first
#print axioms XuGap.TimeRegular.error

end XuGap
