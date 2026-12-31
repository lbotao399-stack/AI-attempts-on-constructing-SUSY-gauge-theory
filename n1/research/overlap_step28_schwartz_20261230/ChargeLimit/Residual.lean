import ChargeLimit.Channels

/-! One scalar equation per index, including spectator words.
The auxiliary scalar t is 1 in the physical tests. Its value 0
will describe a limiting direction at infinity. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

inductive Slot
  | div (α : Fin 4)
  | single (α : Fin 2) (b : Bool)
  | mixed (α β : Fin 2) (l : Paper.Field)
  | pure (α β : Fin 2) (l : Paper.Field)
  deriving Fintype

def element (A : Op T) (u v : T.domain) := ⟪(u:T.H),(A v:T.H)⟫_ℂ

lemma element_eq (A : Op T) (u v : T.domain) :
    element A u v = matrixElement u v A := rfl

lemma drift_scalar (k : Fin 4 → ℂ) (A B : Op T) (u v : T.domain) (t : ℂ) :
    drift (t • k) A B u v = t * drift k A B u v := by
  simp only [drift,momentumForm,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum,mul_assoc]

lemma drift_zero (A B : Op T) (u v : T.domain) : drift 0 A B u v = 0 := by
  simp [drift,momentumForm]

def residual (u v : T.domain) (n : ℕ) (f : Test) (z y w t : ℂ) : Slot → ℂ
  | .div α => element (divCurrent T z y α f) u v
  | .single α b => element (singleAt T z y α n b f) u v - variation T w α b f u v
  | .mixed α β l => element (doubleAt (leftTest T z y α) (rightTest T z y β) n l f) u v -
      t * drift (mixedWeight α β) (T.field l f) (dagger T l f) u v
  | .pure α β l => element (doubleAt (leftTest T z y α) (leftTest T z y β) n l f) u v

namespace TestFamily
variable (B : TestFamily) (V : Kinematics T)

abbrev Equation := B.Probe × Slot

def errorAt (q : B.Equation) (z y w t : ℂ) : ℂ :=
  residual (B.spectator V q.1.2.2.1) (B.spectator V q.1.2.2.2)
    q.1.1 q.1.2.1 z y w t q.2

theorem equations (p : B.Probe) (z y w t : ℂ) :
    (∀ e, B.errorAt V (p,e) z y w t = 0) ↔ B.Checks V z y w (t • mixedWeight) p := by
  simp only [errorAt]
  constructor
  · intro h
    refine ⟨fun α => h (.div α),fun α b => sub_eq_zero.mp (h (.single α b)),?_,?_⟩
    · intro α β l
      rw [Pi.smul_apply,Pi.smul_apply,drift_scalar]
      exact sub_eq_zero.mp (h (.mixed α β l))
    · intro α β l
      rw [drift_zero]
      exact h (.pure α β l)
  · intro h e
    cases e with
    | div α => exact h.div α
    | single α b => exact sub_eq_zero.mpr (h.single α b)
    | mixed α β l =>
      have he := h.mixed α β l
      rw [Pi.smul_apply,Pi.smul_apply,drift_scalar] at he
      exact sub_eq_zero.mpr he
    | pure α β l =>
      have he := h.zero α β l
      rw [drift_zero] at he
      exact he

theorem all_equations (z y w t : ℂ) :
    (∀ q, B.errorAt V q z y w t = 0) ↔ ∀ p, B.Checks V z y w (t • mixedWeight) p := by
  simp only [Prod.forall,B.equations]

theorem physical_equations (z y w : ℂ) :
    (∀ q, B.errorAt V q z y w 1 = 0) ↔ ∀ p, B.Pass V z y w p := by
  rw [B.all_equations,one_smul]

end TestFamily
end ChargeLimit.Physical
