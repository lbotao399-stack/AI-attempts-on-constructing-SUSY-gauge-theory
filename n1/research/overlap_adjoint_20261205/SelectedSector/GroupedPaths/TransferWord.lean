import GroupedPaths.DirectEnds
import GroupedPaths.PhysicalWord

/-! The transfer and independent incoming projection feed the same complete ordered Wick word. Only the fine-root directional estimate enters its cost. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

open OriginalActualThreeListArgumentMatrices948
variable {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
    {e r rp rm sj p : ℝ}
    {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ}

structure IncomingData (α rp rm sj p : ℝ) (Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ) : Prop where
  pos : 0 ≤ rp
  neg : 0 ≤ rm
  spin : 0 ≤ sj
  proj : 0 ≤ p
  plus : Admits α Pplus rp
  minus : Admits α Pminus rm
  charge : Admits α J₀ sj
  occ : Admits α P₁ p
  other : Admits α (fun x => 1 - P₁ x) p

variable [LinearOrder (SignedSlot G)]
omit [DecidableEq G] [DecidableEq J] in
theorem EndBounds.word (z : EndBounds α t δ e r V C)
    (ht : SmallChart t δ) (ha : 0 ≤ α) (he : 0 ≤ e)
    (d : IncomingData α rp rm sj p Pplus J₀ Pminus P₁)
    {n : ℕ} (key : Fin n ↪ ActualSlots F) {w u : ℝ} (hw : 0 < w) (hu : 0 < u)
    (budget : max (rp*sj+rm) (max p 1) * (e+40*δ*t^16) +
      (max (rp*sj+rm) (max p 1) * (3*t^5) * (max (rp*sj) rm+p+1))/(u*w^2) ≤ u) (x : Ω) :
    let op := physicalOpen (Pplus x) (J₀ x) (Pminus x) (P₁ x) (V.particleEnd C x) (V.holeEnd C x)
    let pr := physicalPair (Pplus x) (J₀ x) (Pminus x) (P₁ x) (V.internal C x)
    (∑ out : Finset (SignedSlot G), ‖wordRead op pr key w out‖) ≤ u^n ∧
    (∑ out : Finset (SignedSlot G), w^out.card * ‖wordUnscaled op pr key out‖) ≤ (w*u)^n := by
  obtain ⟨L,l,el⟩ := d.plus
  obtain ⟨N,m,en⟩ := d.minus
  obtain ⟨Z,j,ez⟩ := d.charge
  obtain ⟨P,h,ep⟩ := d.occ
  obtain ⟨Pc,k,ec⟩ := d.other
  obtain ⟨M,i,em⟩ := z.internal
  obtain ⟨Mc,o,eo⟩ := z.complement
  obtain ⟨Ep,_,hp,er⟩ := z.particle
  obtain ⟨Eh,hh,_,eh⟩ := z.hole
  have a : ArgumentBounds L Z Pc N P rp rm sj p :=
    ⟨d.pos, d.neg, d.spin, d.proj, l, m, j, h, k⟩
  have tp := ht.pos
  have dp := ht.nn
  have i' := Paths.both_mono i (show 2*t^5 ≤ 3*t^5 by
    linarith only [show 0 ≤ t^5 by positivity])
  have b := physical_word a i' o (by positivity) hp hh (by positivity) ha x
    (by rw [ec, ep]) (by rw [eo, em]) key hw hu budget
  simpa only [el, en, ez, ep, em, er, eh] using b

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.IncomingData
#print axioms XuGap.GroupedPaths.EndBounds.word
