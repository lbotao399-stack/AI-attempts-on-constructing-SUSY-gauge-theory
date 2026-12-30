import PhysicalKeys.Decoration

/-! Form the connected pieces of each decorated list and recover the original signed numerical coefficient from their exterior product. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)
open OccupiedCover ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m a : ℕ} [NeZero m]
    {U : Ω → Config m} {X : Fin N → Site m} {Z : Y → Site m}
    {D : letter A C k → chains m}

variable {I : Type} (slots : I → List (Fin n))
    (base : I → Finset (ActualNativeFaceSelectorBall851.Site m))
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualExteriorCoefficientRead851
  ActualWickLetterWeight851 ActualWickTablePolynomial851

variable [Fintype Y] [LinearOrder Y] (l : List I) (ordered : l.flatMap slots = List.finRange n)
    (evenSlots : ∀ i, Even (slots i).length) (g : assigned A C k U X Z a D) {h s q B R : ℝ}

def assembled (X : Fin N → Site m) (a : ℕ) (D : letter A C k → chains m)
    (h : ℝ) (τ : assignment A C k key) (x : Ω) :=
  ((groups (areasOf A C k key slots base X a D τ) l).map fun t =>
    reduced A C k h x (t.flatMap (decorate A C k key slots τ))).prod

include ordered evenSlots g in
theorem assembled_eq (h : ℝ) (τ : assignment A C k key) (x : Ω) :
    assembled A C k key slots base l X a D h τ x = state A C k h x (word A C k key τ) := by
  have ev (i : I) : Even (decorate A C k key slots τ i).length := by
    simpa only [decorate,List.length_map] using evenSlots i
  have e := intersection_product A C k g (decorate A C k key slots τ)
    (areasOf A C k key slots base X a D τ)
    (decorations_local A C k key slots base X a D τ) ev h x l
  rw [full_order A C k key slots τ l ordered,reduced,if_pos (allowed A C k key τ)] at e
  exact e.symm

include ordered evenSlots g in
theorem assembled_coeff (hh : 0 < h) (τ : assignment A C k key) (x : Ω) (y : Finset Y) :
    actualOutputCoefficient y (assembled A C k key slots base l X a D h τ x) =
      reading A C k key h τ x y := by
  rw [assembled_eq A C k key slots base l ordered evenSlots g,state_read A C k key hh]

include ordered evenSlots g in
theorem signed_assembly (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b : squareRows C.price q) (x : Ω) (y : Finset Y) :
    HasSum (fun τ : localChoices A C k key s q h 1 =>
      actualOutputCoefficient y (assembled A C k key slots base l X a D h
        (forget A C k key τ) x)) (wordRead (A.read x) (C.read x) key h y) :=
  (independent_sum A C k key ha hh zero_le_one hs o p b x y).congr_fun
    (fun τ => assembled_coeff A C k key slots base l ordered evenSlots g hh (forget A C k key τ) x y)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.assembled
#print axioms XuGap.PhysicalKeys.assembled_eq
#print axioms XuGap.PhysicalKeys.assembled_coeff
#print axioms XuGap.PhysicalKeys.signed_assembly
