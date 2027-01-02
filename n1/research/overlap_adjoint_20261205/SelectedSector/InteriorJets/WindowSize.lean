import Guarded.Stencil
import ConnectedGas.Torus

/-! Count positions of each linear telescope using its interior window alone. The larger remoteness margin is needed for decisions only. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded OccupiedCover ConnectedGas ActualNativeFaceSelectorBall851
open ActualStoredFaceSelectorPrice851 RetainedPaths
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)
    {J : Type} [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (H b : ℕ) (s : Finset (Site (l*m)))

theorem window_size :
    (window o links H b s).guards.length ≤
      coverNumber b (thick l m o H b s) * (2*b+1)^4 * (l^4*4) := by
  let p := thick l m o H b s
  let t := p ×ˢ (Finset.univ : Finset (Site l × Fin 4))
  let u := Finset.univ.filter fun j => parent l m o (anchor (links j).1) ∈ p
  let loc := links.trans (location l m o)
  have sub : Set.MapsTo loc ↑u ↑t := fun j hj =>
    Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hj).2,Finset.mem_univ _⟩
  rw [window,Finset.length_toList]
  refine (Finset.card_le_card_of_injOn _ sub loc.injective.injOn).trans ?_
  unfold t
  rw [Finset.card_product,Finset.card_univ,directions]
  exact Nat.mul_le_mul_right _ (size_le b p)

omit [NeZero l] in
theorem positive_cover (a : ℕ) (v : Finset (Site m)) (hv : v.Nonempty) :
    1 ≤ coverNumber a v := by
  by_contra e
  have h := size_le a v
  rw [show coverNumber a v = 0 by omega,zero_mul] at h
  exact (Finset.card_pos.mpr hv).not_ge h

theorem compress {span total : ℕ} (pos : 1 ≤ span)
    (e : total * l ≤ tileCount H * (l + span)) :
    total ≤ 2 * tileCount H * span := by
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  refine Nat.le_of_mul_le_mul_right (e.trans ?_) hl
  calc
    _ ≤ tileCount H * (l*span + span*l) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.le_mul_of_pos_right l pos) (Nat.le_mul_of_pos_right span hl))
    _ = _ := by ring

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.window_size
#print axioms XuGap.InteriorJets.positive_cover
#print axioms XuGap.InteriorJets.compress
