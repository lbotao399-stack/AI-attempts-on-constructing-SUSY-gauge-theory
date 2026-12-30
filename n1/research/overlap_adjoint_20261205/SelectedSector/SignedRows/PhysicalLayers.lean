import SignedRows.KeyLayers
import SignedRows.PhysicalEnds

/-! A single pair of charged path matrices supplies every word and every field of the physical chart. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths OriginalActualThreeListArgumentMatrices948
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [Fintype J]
  {α e r b rp rm sj p s h q : ℝ}
  {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
  {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ}

structure physicalLayers (α s q : ℝ) (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ)
    (Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ) where
  opened : Paths Ω α (ActualSlots F) (SignedSlot G)
  paired : Paths Ω α (ActualSlots F) (ActualSlots F)
  op : opened.cap s
  sq : squareRows paired.price q
  left : ∀ x, opened.read x = physicalOpen (Pplus x) (J₀ x) (Pminus x)
    (P₁ x) (V.particleEnd C x) (V.holeEnd C x)
  right : ∀ x, paired.read x = physicalPair (Pplus x) (J₀ x) (Pminus x)
    (P₁ x) (V.internal C x)

theorem squareEnds.layers (z : squareEnds α e r b V C)
    (ha : 0 ≤ α) (hb : 1 ≤ b) (he : 0 ≤ e)
    (d : IncomingData α rp rm sj p Pplus J₀ Pminus P₁) :
    Nonempty (physicalLayers α (max (rp*sj+rm) (max p 1)*e)
      (2*(2*((rm+(p+1))*(2*b)*(rp*sj+(p+1))))) V C Pplus J₀ Pminus P₁) := by
  obtain ⟨L,l,el⟩ := d.plus
  obtain ⟨N,m,en⟩ := d.minus
  obtain ⟨Z,j,ez⟩ := d.charge
  obtain ⟨P,hp,ep⟩ := d.occ
  obtain ⟨Pc,k,ec⟩ := d.other
  obtain ⟨M,i,em⟩ := z.internal
  obtain ⟨Mc,hm,hc,eq⟩ := complement M ha hb i
  obtain ⟨Ep,_,hl,er⟩ := z.particle
  obtain ⟨Eh,hh,_,eh⟩ := z.hole
  have a : ArgumentBounds L Z Pc N P rp rm sj p :=
    ⟨d.pos, d.neg, d.spin, d.proj, l, m, j, hp, k⟩
  refine ⟨⟨openPaths L Z Pc N P Ep Eh, pairPaths L Z Pc N P M Mc, a.open_cap he hl hh,
    pair_squares a hm hc, ?_, ?_⟩⟩
  · intro x
    rw [open_read _ _ _ _ _ _ _ ha x (by rw [ec, ep]), el, ez, en, ep, er, eh]
    rfl
  · intro x
    rw [physical_pair_eq _ _ _ _ _ _ _ ha x (by rw [ec, ep]) (eq x), el, ez, en, ep, em]

variable [LinearOrder (SignedSlot G)]

theorem physicalLayers.word (D : physicalLayers α s q V C Pplus J₀ Pminus P₁)
    (ha : 0 ≤ α) (hh : 0 < h) {m : ℕ} (key : Fin m ↪ ActualSlots F) (x : Ω)
    (y : Finset (SignedSlot G)) :
    HasSum (fun τ => wordLayer D.opened D.paired key x τ h y)
      (V.word C Pplus J₀ Pminus P₁ key h x y) := by
  rw [Transfer.word, ← D.left, ← D.right]
  exact word_exact _ _ _ _ ha D.sq hh _

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.physicalLayers
#print axioms XuGap.SignedRows.squareEnds.layers
#print axioms XuGap.SignedRows.physicalLayers.word
