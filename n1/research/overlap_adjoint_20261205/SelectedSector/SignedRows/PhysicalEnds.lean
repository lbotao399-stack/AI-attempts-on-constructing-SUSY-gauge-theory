import SignedRows.RowTable
import SignedRows.Complement
import GroupedPaths.TransferFamily

/-! The two directional ends and the internal square sums suffice on a single chart. This uses the original three argument lists and needs no separately priced complement. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths OriginalActualThreeListArgumentMatrices948
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [Fintype J]
  {α e r b rp rm sj p s h q : ℝ}
  {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
  {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ}

structure squareEnds (α e r b : ℝ) (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) : Prop where
  internal : ∃ M : Paths Ω α F F, squareBoth M.price b ∧ ∀ x, M.read x = V.internal C x
  particle : Directional α (V.particleEnd C) r e
  hole : Directional α (V.holeEnd C) e r

def wordRows (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ)
    (Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ) (s q : ℝ) : Prop :=
  ∀ x, rowData
    (physicalOpen (Pplus x) (J₀ x) (Pminus x) (P₁ x) (V.particleEnd C x) (V.holeEnd C x))
    (physicalPair (Pplus x) (J₀ x) (Pminus x) (P₁ x) (V.internal C x)) s q

theorem squareEnds.rows (z : squareEnds α e r b V C)
    (ha : 0 ≤ α) (hb : 1 ≤ b) (he : 0 ≤ e)
    (d : IncomingData α rp rm sj p Pplus J₀ Pminus P₁) :
    wordRows V C Pplus J₀ Pminus P₁ (max (rp*sj+rm) (max p 1)*e)
      (2*(2*((rm+(p+1))*(2*b)*(rp*sj+(p+1))))) := by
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
  intro x
  simpa only [el, en, ez, ep, em, er, eh] using
    physical_rows a he hl hh hm hc ha x (by rw [ec, ep]) (eq x)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.squareEnds
#print axioms XuGap.SignedRows.wordRows
#print axioms XuGap.SignedRows.squareEnds.rows
