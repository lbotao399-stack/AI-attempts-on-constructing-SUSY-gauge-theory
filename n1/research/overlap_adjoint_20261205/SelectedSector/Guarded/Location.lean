import Guarded.Cell

/-! Inject the physical SU(2) fine links into a coarse site with exactly four directions and all fine offsets. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

omit [NeZero m] [NeZero l] in
theorem anchor_injective : Function.Injective (@anchor l) := by
  have h (x y : Fin l) (e : (x.val : ZMod l) = (y.val : ZMod l)) : x = y := by
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt x.isLt,ZMod.val_natCast_of_lt y.isLt] at hv
    exact Fin.ext hv
  rintro ⟨x,y,z,w⟩ ⟨a,b,c,d⟩ e
  exact Prod.ext (h x a (congrFun e 0)) (Prod.ext (h y b (congrFun e 1))
    (Prod.ext (h z c (congrFun e 2)) (h w d (congrFun e 3))))

def location (l m : ℕ) [NeZero l] [NeZero m] (o : Index) :
    ActualFiniteSU2OverlapU01.Link (l*m) ↪ Site m × (Site l × Fin 4) where
  toFun j := (parent l m o (anchor j.1),offset l m o (anchor j.1),j.2)
  inj' := by
    intro i j e
    exact Prod.ext (anchor_injective (unique_site o (congrArg Prod.fst e)
      (congrArg (fun u => u.2.1) e))) (congrArg (fun u => u.2.2) e)

omit [NeZero m] in
theorem directions : Fintype.card (Site l × Fin 4) = l^4 * 4 := by
  simp only [Fintype.card_prod,Site,Fintype.card_fun,ZMod.card,Fintype.card_fin]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.anchor_injective
#print axioms XuGap.Guarded.location
#print axioms XuGap.Guarded.directions
