import TargetThinColours.Power

/-! A coloring of an ordered tuple is an independent injection on each fiber of the site and chirality map. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
abbrev Row (r : Fin j → Root N) (x : Root N) := {i : Fin j // r i = x}

def liftColour (r : Fin j → Root N)
    (a : ∀ x, Row r x ↪ Fin 3) (i : Fin j) : Fin 3 :=
  a (r i) ⟨i,rfl⟩

theorem lift_at {r : Fin j → Root N} (a : ∀ x, Row r x ↪ Fin 3)
    {i : Fin j} {x : Root N} (e : r i = x) :
    liftColour r a i = a x ⟨i,e⟩ := by
  subst x
  rfl

theorem place_eq_iff (x y : Root N) (a b : Fin 3) :
    place x a = place y b ↔ x = y ∧ a = b := by
  simp [place,Prod.ext_iff,and_assoc,and_left_comm,and_comm]

theorem lift_mem (r : Fin j → Root N)
    (a : ∀ x, Row r x ↪ Fin 3) : liftColour r a ∈ choices r := by
  rw [mem_choices]
  intro i k h
  obtain ⟨he,hu⟩ := (place_eq_iff _ _ _ _).mp h
  rw [lift_at a he] at hu
  exact congrArg Subtype.val ((a (r k)).injective hu)

def colourFibres (r : Fin j → Root N) : ↥(choices r) ≃ (∀ x, Row r x ↪ Fin 3) where
  toFun u x := ⟨fun i => u.1 i.1,by
    intro i k h
    refine Subtype.ext ((mem_choices r u.1).mp u.2 ?_)
    exact (place_eq_iff _ _ _ _).mpr ⟨i.2.trans k.2.symm,h⟩⟩
  invFun a := ⟨liftColour r a, lift_mem r a⟩
  left_inv _ := rfl
  right_inv a := by
    funext x
    ext1 i
    exact lift_at a i.2

theorem volume (r : Fin j → Root N) :
    (choices r).card = ∏ x : Root N,
      let k := (univ.filter fun i => r i = x).card
      k.factorial * Nat.choose 3 k := by
  rw [← Fintype.card_coe,Fintype.card_congr (colourFibres r),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro x _
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]
  simp [Row,Fintype.card_subtype]

end
end TargetThinColours

#print axioms TargetThinColours.Row
#print axioms TargetThinColours.liftColour
#print axioms TargetThinColours.lift_at
#print axioms TargetThinColours.place_eq_iff
#print axioms TargetThinColours.lift_mem
#print axioms TargetThinColours.colourFibres
#print axioms TargetThinColours.volume
