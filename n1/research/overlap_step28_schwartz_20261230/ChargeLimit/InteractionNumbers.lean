import ChargeLimit.FullRead

/-! The two interaction exclusions in Paper.Target, expressed entirely
using numbers of orders at most four. The scale diagnostic keeps the
original quantifiers over all real exponents and all pairs of tests. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Ordered
open Physical

def connected (m : Word → ℂ) (f g : Test) :=
  m [(.bilinear false,f),(.bilinear true,g)] - m [(.bilinear false,f)] * m [(.bilinear true,g)]

def RunningTwoPoint (m : Word → ℂ) : Prop :=
  (∃ f g, connected m f g ≠ 0) ∧
    (¬ ∃ (d : ℝ) (L : Test → Test → ℂ), (∃ f g, L f g ≠ 0) ∧
      ∀ (f g : Test) (f' g' : ℝ → Test),
        (∀ s > 0, ∀ x, f' s (s • x) = f x) → (∀ s > 0, ∀ x, g' s (s • x) = g x) →
          Tendsto (fun s => (s ^ (-d) : ℝ) * connected m (f' s) (g' s)) (𝓝[>] 0) (𝓝 (L f g)))

def OddWitness (m : Word → ℂ) : Prop :=
    ∃ (l : Fin 4 → Paper.Field) (f : Fin 4 → Test), (∀ j, (l j).fermionic) ∧
      let v := fun s : List (Fin 4) => m (s.map fun j => (l j,f j))
      v [0,1,2,3] ≠ v [0,1] * v [2,3] - v [0,2] * v [1,3] + v [0,3] * v [1,2]

def InteractionNumbers (m : Word → ℂ) : Prop := RunningTwoPoint m ∧ OddWitness m

theorem interacting_iff {T : QuantumTheory} (V : Kinematics T) :
    Interacting T ↔ InteractionNumbers (vacuumNumber V) := by
  have he (w : Word) : vacuumNumber V w =
      ⟪(vacuum V:T.H),(T.word w (vacuum V):T.H)⟫_ℂ := by
    rw [vacuumNumber,vec,product_word]
    rfl
  have hc (f g) : connected (vacuumNumber V) f g = T.twoPoint (vacuum V) f g := rfl
  unfold InteractionNumbers RunningTwoPoint OddWitness
  rw [and_assoc]
  simp only [hc,he]
  constructor
  · exact fun h => h (vacuum V) rfl
  · intro h Ω hΩ
    have ha : Ω = vacuum V := Subtype.ext hΩ
    subst Ω
    exact h

end ChargeLimit.Ordered
