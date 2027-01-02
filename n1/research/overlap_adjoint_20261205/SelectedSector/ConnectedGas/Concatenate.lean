import ConnectedGas.ListPrice

/-! The complete bill and retained chain price factor across the original occurrences even when the signed Wick coefficient couples letters from different occurrences. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m a : ℕ} [NeZero m] {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site m}
    {Z : Y → ActualFiniteSU2OverlapU01.Site m}
    (D : letter A C k → chains m)

def letters (t : PhysicalKeys.roster A C k key s q h) :=
  word A C k (key t.1) (selection A C k key t)

def concatenate (u : Fin n → PhysicalKeys.roster A C k key s q h) :=
  (List.finRange n).flatMap (letters A C k key ∘ u)

theorem list_product {V : Type} (f : V → ℝ) (v : Fin n → List V) :
    (((List.finRange n).flatMap v).map f).prod =
      ∏ i, ((v i).map f).prod := by
  have aux (l : List (Fin n)) :
      ((l.flatMap v).map f).prod = (l.map (fun i => ((v i).map f).prod)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_cons,List.prod_cons]
  rw [aux,List.finRange,List.map_ofFn,List.prod_ofFn]
  rfl

theorem total_bill (u : Fin n → PhysicalKeys.roster A C k key s q h) :
    bill A C k s q h (concatenate A C k key u) =
      ∏ i, amount A C k key (u i) := by
  rw [bill,concatenate,list_product]
  exact Finset.prod_congr rfl fun i _ => billed A C k (key (u i).1) s q h
    (selection A C k key (u i))

def fullSize (t : PhysicalKeys.roster A C k key s q h) :=
  Real.exp (∑ i, ((paths A C k key D t i).size:ℝ))

theorem total_chains (u : Fin n → PhysicalKeys.roster A C k key s q h) :
    chainsCost A C k D (concatenate A C k key u) =
      (∏ i, fullSize A C k key D (u i)) * ∏ i, residual A C k key (u i) := by
  rw [chainsCost,concatenate,list_product,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e := chains_word A C k (key (u i).1) D (selection A C k key (u i))
  rw [reserved,Nat.cast_sum,Real.exp_add] at e
  exact e

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.letters
#print axioms XuGap.ConnectedGas.concatenate
#print axioms XuGap.ConnectedGas.list_product
#print axioms XuGap.ConnectedGas.total_bill
#print axioms XuGap.ConnectedGas.fullSize
#print axioms XuGap.ConnectedGas.total_chains
