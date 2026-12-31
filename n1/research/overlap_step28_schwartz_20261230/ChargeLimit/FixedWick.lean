import ChargeLimit.WickSquare
import ChargeLimit.InteractionNumbers
import ChargeLimit.Reference

/-! Return from the four symmetrized current measurements to actual
field labels in the target. Both profiles occur twice. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical.Wick
open Cells Ordered
variable {T : QuantumTheory}

def Profiles (f g : Test) (u : Fin 4 → Test) : Prop :=
  u = ![g,f,f,g] ∨ u = ![g,f,g,f] ∨ u = ![f,g,f,g] ∨ u = ![f,g,g,f]

def FixedWitness (m : Word → ℂ) (f g : Test) : Prop :=
  ∃ (l : Fin 4 → Paper.Field) (u : Fin 4 → Test), Profiles f g u ∧
    (∀ j, (l j).fermionic) ∧
      let v := fun s : List (Fin 4) => m (s.map fun j => (l j,u j))
      v [0,1,2,3] ≠ v [0,1] * v [2,3] - v [0,2] * v [1,3] + v [0,3] * v [1,2]

theorem FixedWitness.odd {m : Word → ℂ} {f g : Test} (h : FixedWitness m f g) :
    OddWitness m := by
  obtain ⟨l,u,_,h⟩ := h
  exact ⟨l,u,h⟩

lemma fermion {l : Paper.Field} (h : parity l = true) : l.fermionic := by
  cases l <;> simp [parity,Paper.Field.fermionic] at h ⊢

lemma fixed_of_not_free (V : Kinematics T) {f g : Test}
    (h : ¬ PairedFree (expectation V) f g) : FixedWitness (vacuumNumber V) f g := by
  by_contra hn
  have he (i j k l : Test) (hp : Profiles f g ![i,j,k,l]) : Free (expectation V) i j k l := by
    intro a b c d ha hb hc hd
    apply sub_eq_zero.mpr
    by_contra hw
    apply hn
    refine ⟨![a,b,c,d],![i,j,k,l],hp,?_,hw⟩
    intro r
    fin_cases r
    · exact fermion ha
    · exact fermion hb
    · exact fermion hc
    · exact fermion hd
  exact h ⟨he _ _ _ _ (.inl rfl),he _ _ _ _ (.inr (.inl rfl)),
    he _ _ _ _ (.inr (.inr (.inl rfl))),he _ _ _ _ (.inr (.inr (.inr rfl)))⟩

end ChargeLimit.Physical.Wick
