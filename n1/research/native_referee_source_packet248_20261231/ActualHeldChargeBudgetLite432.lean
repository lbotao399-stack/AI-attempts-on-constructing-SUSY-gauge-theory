import Mathlib.Tactic
import Mathlib.Analysis.Normed.Ring.Basic
noncomputable section
namespace ActualHeldChargeBudgetLite432
open scoped BigOperators
structure Within {X : Type} [NormedAddCommGroup X] (B r : ℝ) (x y : X) : Prop where
  left : ‖x‖ ≤ B
  right : ‖y‖ ≤ B
  bound : ‖x-y‖ ≤ r
variable {A I : Type} [NormedRing A] [Fintype I]
def Charge (ε a b : ℝ) (x y : A) : Prop :=
  a ≤ b ∧ Within a ((b-a)*ε) x y

theorem actualHeldChargeBudget
    (f g : I→A) (ε V D : ℝ)
    (he : 0≤ε) (hD : 0≤D)
    (hv : (∑ i, ‖f i‖) + (∑ i, ‖g i‖) ≤ V)
    (hd : (∑ i, ‖f i-g i‖) ≤ ε*D) :
    ∃ a b : I→ℝ,
      (∀ i, Charge ε (a i) (b i) (f i) (g i)) ∧
      (∑ i,b i) ≤ V+D := by
  let a : I→ℝ := fun i => ‖f i‖ + ‖g i‖
  by_cases hp : 0<ε
  · let b : I→ℝ := fun i => a i + ‖f i-g i‖/ε
    refine ⟨a,b,?_,?_⟩
    · intro i
      have hx : 0≤‖f i-g i‖/ε := div_nonneg (norm_nonneg _) he
      refine ⟨le_add_of_nonneg_right hx,?_,?_,?_⟩
      · dsimp [a]; exact le_add_of_nonneg_right (norm_nonneg _)
      · dsimp [a]; exact le_add_of_nonneg_left (norm_nonneg _)
      · change ‖f i-g i‖≤(a i+‖f i-g i‖/ε-a i)*ε
        rw [add_sub_cancel_left]
        rw [div_mul_cancel₀ _ hp.ne']
    · calc
        _ = (∑ i, ‖f i‖) + (∑ i, ‖g i‖) + (∑ i, ‖f i-g i‖)/ε := by
          simp [b,a,Finset.sum_add_distrib,Finset.sum_div]
        _ ≤ V+D := add_le_add hv ((div_le_iff₀ hp).2 (by simpa [mul_comm] using hd))
  · have heq : ε=0 := le_antisymm (le_of_not_gt hp) he
    have hsame (i : I) : f i=g i := by
      have hi : ‖f i-g i‖≤∑ j, ‖f j-g j‖ := by
        classical
        exact Finset.single_le_sum (fun j _ => norm_nonneg (f j-g j)) (Finset.mem_univ i)
      have hz : ‖f i-g i‖=0 := le_antisymm
        (hi.trans (by simpa [heq] using hd)) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hz)
    refine ⟨a,a,?_,?_⟩
    · intro i
      refine ⟨le_rfl,?_,?_,?_⟩
      · dsimp [a]; exact le_add_of_nonneg_right (norm_nonneg _)
      · dsimp [a]; exact le_add_of_nonneg_left (norm_nonneg _)
      · simp [hsame i]
    · calc
        _ = (∑ i, ‖f i‖) + (∑ i, ‖g i‖) := by simp [a,Finset.sum_add_distrib]
        _ ≤ V+D := hv.trans (le_add_of_nonneg_right hD)
end ActualHeldChargeBudgetLite432
end

#print axioms ActualHeldChargeBudgetLite432.actualHeldChargeBudget
