import VisibleFlow.Section

/-! The missing order-four law can be imposed without changing the space, samples, readings, component maps or spin action. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable (T : Tests X V)

theorem residual (x : X) :
    cycle T x - split T (cycle T x) = x - split T x := by
  have e : split T (cycle T x) = split T (T.turn x) :=
    split_eq T (fun a => by rw [sample_cycle,T.before])
  rw [e]
  change split T (T.turn x) + (x - split T x) - split T (T.turn x) = x - split T x
  abel

theorem cycle_four (x : X) : cycle T (cycle T (cycle T (cycle T x))) = x := by
  have e : split T (cycle T (cycle T (cycle T (cycle T x)))) = split T x :=
    split_eq T (fun a => by simp only [sample_cycle,rho_four])
  have h := residual T (cycle T (cycle T (cycle T x)))
  have h' := ((h.trans (residual T (cycle T (cycle T x)))).trans
    (residual T (cycle T x))).trans (residual T x)
  rw [e] at h'
  exact sub_left_inj.mp h'

def period : Tests X V :=
  { T with turn := cycle T, before := sample_cycle T }

theorem act_four (x : Responses X) :
    (period T).act ((period T).act ((period T).act ((period T).act x))) = x :=
  funext fun α => cycle_four T (x α)

theorem spin_four {n : ℕ} (p : 0 < n) (v : V n) :
    T.spin n (T.spin n (T.spin n (T.spin n v))) = v := by
  apply T.check p
  intro a l e
  simp only [T.after _ p]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,
    show phase l * phase l * phase l * phase l = 1 by simpa [pow_succ] using phase_four l,
    one_mul]

end VisibleFlow

#print axioms VisibleFlow.residual
#print axioms VisibleFlow.cycle_four
#print axioms VisibleFlow.act_four
#print axioms VisibleFlow.spin_four
