import GoT.Defs

/-!
# Causal plateaux and weak limits on compact local words
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

def Plateau (R : ℝ) (f : Test) (η : ℝ → ℂ) : Prop :=
  ∀ x : E4, √(spaceSq x) < R + |x 0| → f x = η (x 0)

def MatrixLimit (T : Theory) (X : ℕ → Module.End ℂ T.U.smooth)
    (Q : Module.End ℂ T.U.smooth) : Prop :=
  ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
    Tendsto (fun n => ⟪(w : T.H),(X n v : T.H)⟫_ℂ) atTop (𝓝 ⟪(w : T.H),(Q v : T.H)⟫_ℂ)

def Channel (T : Theory) (J : T.L) (Q : Module.End ℂ T.U.smooth) : Prop :=
  ∃ (R : ℕ → ℝ) (f : ℕ → Test) (η : ℕ → ℝ → ℂ), Tendsto R atTop atTop ∧
    (∀ n, HasCompactSupport (f n) ∧ ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      (∫ t, η n t) = 1 ∧ Plateau (R n) (f n) (η n)) ∧
    MatrixLimit T (fun n => T.field J (f n)) Q

def Inputs (T : Theory) : Prop :=
  (∀ a, Channel T (T.J 0 a) (T.Q a)) ∧
  (∀ a, Channel T (T.Jb 0 a) (T.Qb a))

#print axioms WeakWard.Plateau
#print axioms WeakWard.MatrixLimit
#print axioms WeakWard.Channel
#print axioms WeakWard.Inputs
end WeakWard
