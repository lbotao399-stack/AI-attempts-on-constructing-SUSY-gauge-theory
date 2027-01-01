import ExactContacts.JetSeed
import ExactContacts.AllPeriods

/-!
# Recovering the original label from the derivative coefficients

Here the input on each new column is one representative of its class.
The result will be applied to an explicit bare family. No normalization
of an interacting column by a bare one is required in the gap theorem.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.OneMap TotalJets TensorJets
namespace ExactContacts.Jet

variable {tr : Trajectory}

def Lift (R : Renormalization tr) : Prop :=
  ∀ n, ∀ V ∈ fresh n (old n), ∃ P, V.val = classicalZero.mkQ P ∧
    ∀ i N, R.ren i N V = Finsupp.single [] P

theorem canonical_lift (tr : Trajectory) : Lift (canonical tr) :=
  fun _ V _ => ⟨sectionMap V,(section_rep V).symm,fun i N => canonical_row tr i N V⟩

theorem lift_extension (J : ℕ → Renormalization tr) (b : Seeds J)
    (h : ∀ n, Lift (J n)) : Lift (family J b) := by
  intro n V v
  obtain ⟨P,p,a⟩ := h (n+1) n V v
  refine ⟨P,p,fun i N => averaged_initial _ _ _ _ _ ?_⟩
  change (completion J b).ren i N V = _
  have m : (completion J b).ren i N V = (packed (J (n+1))).ren i N V :=
    congrFun (congrFun (at_origin J b v) i) N
  rw [m,packed_initial _ _ _ _ _ (a i N)]

variable {R : Renormalization tr}

theorem Lift.chosen (h : Lift R) : Lift (ExactContacts.chosen R) := by
  intro n V v
  obtain ⟨P,a,g⟩ := h n V v
  refine ⟨chooseRows P,a.trans (choose_class P).symm,fun i N => ?_⟩
  apply Finsupp.ext
  intro γ
  rw [chosen_row,g,Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp

theorem Lift.normal (h : Lift R) (r : Regular R) (s : Covariant R) :
    Normalized old (packed R) := by
  refine ⟨r,packed_covariant s,?_⟩
  intro n V v t
  obtain ⟨P,a,g⟩ := h n V ⟨v,t⟩
  refine ⟨P,funext fun i => funext fun N => ?_,a⟩
  rw [plainFam_apply]
  exact packed_initial _ _ _ _ _ (g i N)

end ExactContacts.Jet
