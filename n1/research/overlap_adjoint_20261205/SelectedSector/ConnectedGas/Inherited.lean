import ConnectedGas.Equality
import PhysicalKeys.Numbered

/-! Use the actual signed inherited slots. Antisymmetry follows from the physical continuation on this list alone, including at off-cap arguments. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths
open OriginalActualThreeListArgumentMatrices948 OriginalOffcapInheritedThreeListPair948
variable {Ω f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f]
    [LinearOrder (SignedSlot g)] {n : I → ℕ} {N : ℕ} {α s q h : ℝ}
    {V : Transfer Ω f g J} {D : Ω → Matrix (f ⊕ g) J ℂ}
    {Pplus J₀ Pminus P : Ω → Matrix f f ℂ}
    (L : physicalLayers α s q V D Pplus J₀ Pminus P)
    (e : Fin N ≃ ActualSlots f) (key : ∀ i, Fin (n i) ↪ SignedSlot f)

def inherited (f : Type) : SignedSlot f ↪ ActualSlots f where
  toFun i := Sum.inr (Sum.inl i)
  inj' _ _ eq := Sum.inl.inj (Sum.inr.inj eq)

def code (i : SignedSlot f) := e.symm (inherited f i)

def inputKeys (i : I) := numbered e ((key i).trans (inherited f))

def inputLists (i : I) := (List.finRange (n i)).map (key i)

omit [Fintype f] [DecidableEq f] in
theorem code_order (i : I) :
    (inputLists key i).map (code e) = (List.finRange (n i)).map (inputKeys e key i) := by
  rw [inputLists,List.map_map]
  rfl

omit [LinearOrder (SignedSlot g)] in
theorem inherited_skew (x : Ω) (i j : SignedSlot f) :
    (restrictPair L.paired e.toEmbedding).read x (code e i) (code e j) +
      (restrictPair L.paired e.toEmbedding).read x (code e j) (code e i) = 0 := by
  change L.paired.read x (e (code e i)) (e (code e j)) +
    L.paired.read x (e (code e j)) (e (code e i)) = 0
  rw [L.right]
  simp only [code,Equiv.apply_symm_apply,physicalPair,continuedPair,inherited,Function.Embedding.coeFn_mk,
    actualSide,if_true]
  ring

def inheritRead (x : Ω) (y : Finset (SignedSlot g)) :=
  observe (code e) ((restrictPair L.paired e.toEmbedding).read x) (inherited_skew L e x)
    ((restrictOpen L.opened e.toEmbedding).read x) [] [] y

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.inherited
#print axioms XuGap.ConnectedGas.code
#print axioms XuGap.ConnectedGas.inputKeys
#print axioms XuGap.ConnectedGas.inputLists
#print axioms XuGap.ConnectedGas.code_order
#print axioms XuGap.ConnectedGas.inherited_skew
#print axioms XuGap.ConnectedGas.inheritRead
