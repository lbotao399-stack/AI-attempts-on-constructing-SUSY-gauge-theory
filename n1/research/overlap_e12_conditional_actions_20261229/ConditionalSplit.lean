import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The two conjugation weights distinguish the fields acted on. -/
theorem combinations (g l : X) :
    (4:ℝ) • (g+l) - (2:ℝ) • ((1/2:ℝ) • g + (2:ℝ) • l) = (3:ℝ) • g ∧
    (2:ℝ) • ((1/2:ℝ) • g + (2:ℝ) • l) - (g+l) = (3:ℝ) • l := by
  have q : (2:ℝ) • ((1/2:ℝ) • g + (2:ℝ) • l) = g + (4:ℝ) • l := by
    rw [smul_add,smul_smul,smul_smul]
    norm_num
  rw [q,smul_add]
  have h (x : X) : (4:ℝ) • x = (3:ℝ) • x + x := by
    rw [show (4:ℝ) = 3+1 by norm_num, add_smul, one_smul]
  rw [h g,h l]
  constructor <;> abel

theorem remove_three (I : Submodule ℝ X) (x : X)
    (hx : (3:ℝ) • x ∈ I) : x ∈ I := by
  have h := I.smul_mem (1/3:ℝ) hx
  rw [smul_smul] at h
  norm_num at h
  exact h

theorem separate_actions (I : Submodule ℝ X) (G L S T : X → X)
    (scale : ∀ x ∈ I, S x ∈ I) (unscale : ∀ x ∈ I, T x ∈ I)
    (preserve : ∀ x ∈ I, G x + L x ∈ I)
    (conjugate : ∀ x, S (G (T x) + L (T x)) = (1/2:ℝ) • G x + (2:ℝ) • L x)
    (x : X) (hx : x ∈ I) :
    G x ∈ I ∧ L x ∈ I := by
  have a := preserve x hx
  have b := scale _ (preserve _ (unscale x hx))
  rw [conjugate] at b
  have c := I.smul_mem (2:ℝ) b
  have d := combinations (G x) (L x)
  refine ⟨remove_three I _ ?_,remove_three I _ ?_⟩
  · rw [←d.1]
    exact I.sub_mem (I.smul_mem (4:ℝ) a) c
  rw [←d.2]
  exact I.sub_mem c a

theorem rescaled_charge (I : Submodule ℝ X) (g l : X) (q : ℝ)
    (hg : g ∈ I) (hl : l ∈ I) : q • g + l ∈ I :=
  I.add_mem (I.smul_mem q hg) hl

omit [AddCommGroup X] [Module ℝ X] in
/-- Pullback through any change with the indicated left inverse. -/
theorem transport_intertwines (R R' F U : X → X)
    (inv : Function.LeftInverse U F) (act : ∀ x, R' x = F (R (U x))) (x : X) :
    R' (F x) = F (R x) := by rw [act,inv x]

theorem transport_preserves (I I' : Submodule ℝ X) (R F U : X → X)
    (take : ∀ x ∈ I, F x ∈ I') (back : ∀ x ∈ I', U x ∈ I)
    (preserve : ∀ x ∈ I, R x ∈ I) (x : X) (hx : x ∈ I') :
    F (R (U x)) ∈ I' := take _ (preserve _ (back _ hx))

#print axioms Overlap.Conditional.combinations
#print axioms Overlap.Conditional.remove_three
#print axioms Overlap.Conditional.separate_actions
#print axioms Overlap.Conditional.rescaled_charge
#print axioms Overlap.Conditional.transport_intertwines
#print axioms Overlap.Conditional.transport_preserves

end Overlap.Conditional
