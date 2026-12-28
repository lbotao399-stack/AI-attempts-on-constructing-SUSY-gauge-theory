import XuGap.ContinuumSector

/-!
# A fixed adjoint name for every Hermitian field

Fix both members of a conjugate pair if their point forms already
agree on the full domain. No field, smear, grade or algebra changes.
This permits repeated names for the same distribution.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (G : ContinuumFields R ι)


def ContinuumFields.realForm (i : ι) : Prop :=
  ∀ x u v, (G.form i).read x u v = star ((G.form i).read x v u)

theorem ContinuumFields.realForm_conjugate (i : ι) (h : G.realForm (G.conjugate i)) :
    G.realForm i := by
  intro x u v
  have e := h x u v
  rw [G.adjoint,G.adjoint,star_star] at e
  exact e.symm

def ContinuumFields.fixedConjugate (i : ι) : ι :=
  if G.realForm i then i else G.conjugate i

theorem ContinuumFields.fixed_involutive : Function.Involutive G.fixedConjugate := by
  intro i
  by_cases h : G.realForm i
  · simp [fixedConjugate,h]
  have k := mt (G.realForm_conjugate i) h
  simp [fixedConjugate,h,k,G.involutive i]

def ContinuumFields.fixedNames : ContinuumFields R ι := { G with
  conjugate := G.fixedConjugate
  involutive := G.fixed_involutive
  same i := by
    unfold fixedConjugate
    split
    · rfl
    exact G.same i
  adjoint i x u v := by
    unfold fixedConjugate
    split
    · rename_i h
      exact h x u v
    exact G.adjoint i x u v }

theorem ContinuumFields.fixed_real {i : ι} (h : G.realForm i) :
    G.fixedNames.conjugate i = i := if_pos h

theorem ContinuumFields.fixed_smear (i : ι) (f : SpaceTest) :
    G.fixedNames.smear i f = G.smear i f := rfl

#print axioms XuGap.ContinuumFields.realForm_conjugate
#print axioms XuGap.ContinuumFields.fixed_involutive
#print axioms XuGap.ContinuumFields.fixed_real
#print axioms XuGap.ContinuumFields.fixed_smear

end XuGap
