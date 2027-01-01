import TargetSectorTransfer.Average
import TargetSectorTransfer.Smear

/-! Read back arbitrary field equalities and the Ward identity from almost every sector. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

open SectorIdentity
variable {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V} {W : Wightman o T}

/-- The two tests and the two labels may be different. -/
theorem fields (dec : Decomposes o T W P F) (u v : V) (f g : Test)
    (h : ∀ᵐ s ∂P, (F s).field u f = (F s).field v g) : T.field u f = T.field v g := by
  let p : Fin 2 → Word V := ![[(u,f)],[(v,g)]]
  have e (U : Theory V) (x : U.domain) :
      combo U ![1,-1] p x = U.field u f x - U.field v g x := by
    rw [combo, Fin.sum_univ_two]
    change (1:ℂ) • U.field u f x + (-1:ℂ) • U.field v g x = _
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  rw [← e]
  refine reflect dec _ _ ?_ x
  filter_upwards [h] with s hs y
  rw [e, hs, sub_self]

theorem zero_field (dec : Decomposes o T W P F) (v : V) (f : Test)
    (h : ∀ᵐ s ∂P, Laws.op (dec.wightman s) f v = 0) : Laws.op W f v = 0 := by
  rw [← map_zero (Laws.op W f)]
  refine fields dec _ _ _ _ ?_
  filter_upwards [h] with s hs
  exact hs.trans (map_zero (Laws.op (dec.wightman s) f)).symm

theorem read_rotations (dec : Decomposes o T W P F)
    (h : ∀ᵐ s ∂P, Ward.Rotates o (F s) δ) : Ward.Rotates o T δ := by
  intro A B hc α v f
  let v' := ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v)
  have e (U : Theory V) (H : Wightman o U) :
      U.field v' f = ∑ β, (A⁻¹).val α β • U.field (δ β (o.rot (A,B) v)) f := by
    change Laws.op H f v' = _
    simp only [v', map_sum, map_smul]
    rfl
  rw [← e T W]
  refine fields dec _ _ _ _ ?_
  filter_upwards [h] with s hs
  rw [e _ (dec.wightman s), hs A B hc]

theorem read_ward (dec : Decomposes o T W P F) (d : Module.End ℂ V)
    (h : ∀ᵐ s ∂P, Ward.Vanishes o (F s) d) : Ward.Vanishes o T d := by
  intro w Ω hΩ
  have hv : Ω = vac W := Subtype.ext hΩ
  subst Ω
  have a := Ward.Vanish.mean_vary W dec.wightman (vac W) (mean dec) d [] w
  refine a.2.symm.trans (integral_eq_zero_of_ae ?_)
  filter_upwards [h] with s hs
  exact hs w (vac (dec.wightman s)) rfl

end
end TargetReconstruction.SectorTransfer
