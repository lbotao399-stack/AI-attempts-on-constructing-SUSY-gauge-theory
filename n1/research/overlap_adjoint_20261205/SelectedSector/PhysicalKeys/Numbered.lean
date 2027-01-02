import PhysicalKeys.Assembly
import SignedRows.PhysicalLayers

/-! An arbitrary equivalence numbers the physical keys. Sending to the number of a signed target is exactly sending to that target in all three original lists. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y K : Type} {α s q B : ℝ} {n N : ℕ}
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (equiv : Fin N ≃ K)

def numbered (key : Fin n ↪ K) := key.trans equiv.symm.toEmbedding

theorem target (key : Fin n ↪ K) (i : Fin n) :
    equiv (numbered equiv key i) = key i := equiv.apply_symm_apply _

theorem read_numbered [Fintype Y] [LinearOrder Y] (key : Fin n ↪ K) (h : ℝ)
    (x : Ω) (y : Finset Y) :
    wordRead ((restrictOpen A equiv.toEmbedding).read x)
      ((restrictPair C equiv.toEmbedding).read x) (numbered equiv key) h y =
    wordRead (A.read x) (C.read x) key h y := by
  have op : ∀ i y, (restrictOpen A equiv.toEmbedding).read x (numbered equiv key i) y =
      A.read x (key i) y := by
    intro i y
    change A.read x (equiv (numbered equiv key i)) y = _
    rw [target]
  have pair : ∀ i j, (restrictPair C equiv.toEmbedding).read x (numbered equiv key i)
      (numbered equiv key j) = C.read x (key i) (key j) := by
    intro i j
    change C.read x (equiv (numbered equiv key i)) (equiv (numbered equiv key j)) = _
    rw [target,target]
  simp only [wordRead,op,pair]

open OriginalActualThreeListArgumentMatrices948
variable {f g J : Type} [Fintype f] [DecidableEq f] [Fintype g] [Fintype J]
    [LinearOrder (SignedSlot g)] {V : Transfer Ω f g J}
    {D : Ω → Matrix (f ⊕ g) J ℂ} {Pplus J₀ Pminus P₁ : Ω → Matrix f f ℂ}
    (L : physicalLayers α s q V D Pplus J₀ Pminus P₁)
    (e : Fin N ≃ ActualSlots f)

theorem transfer_read (key : Fin n ↪ ActualSlots f) (h : ℝ) (x : Ω) (y : Finset (SignedSlot g)) :
    wordRead ((restrictOpen L.opened e.toEmbedding).read x)
      ((restrictPair L.paired e.toEmbedding).read x) (numbered e key) h y =
    V.word D Pplus J₀ Pminus P₁ key h x y := by
  rw [read_numbered,L.left,L.right]
  rfl

def enumerate (f : Type) [Fintype f] : Fin (Fintype.card (ActualSlots f)) ≃ ActualSlots f :=
  (Fintype.equivFin _).symm

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.numbered
#print axioms XuGap.PhysicalKeys.target
#print axioms XuGap.PhysicalKeys.read_numbered
#print axioms XuGap.PhysicalKeys.transfer_read
#print axioms XuGap.PhysicalKeys.enumerate
