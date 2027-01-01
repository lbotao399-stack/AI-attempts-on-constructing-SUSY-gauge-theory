import YM.Lattice.Subdivision

/-! Exact physical parent-fiber address for the installed raw lattice ratio.
    This keeps the original centered block and does not introduce a hard-two
    multiplicity or a new measure. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace YM.Lattice

variable {c f : Side}

def actualAuthorRatioParentFiber432 (g : Ratio c f) (o : Site c) :
    {x : Site f // g.parent x = o} ≃ Site g.count where
  toFun x := g.residue x.val
  invFun r := ⟨g.assemble (o,r), g.assemble_parent (o,r)⟩
  left_inv x := by
    apply Subtype.ext
    change g.assemble (o,g.residue x.val) = x.val
    calc
      g.assemble (o,g.residue x.val) =
          g.assemble (g.parent x.val,g.residue x.val) :=
        congrArg (fun z : Site c => g.assemble (z,g.residue x.val)) x.property.symm
      _ = x.val := g.unpack_at x.val
  right_inv r := g.assemble_res (o,r)

theorem actualAuthorRatioParentFiberCard432 (g : Ratio c f) (o : Site c) :
    Fintype.card {x : Site f // g.parent x = o} = g.count.val ^ 4 :=
  (Fintype.card_congr (actualAuthorRatioParentFiber432 g o)).trans (site_card g.count)

theorem actualAuthorRatioParentFiberSum432 {A : Type*} [AddCommMonoid A]
    (g : Ratio c f) (o : Site c) (w : Site f → A) :
    (∑ x : {x : Site f // g.parent x = o}, w x.val) =
      ∑ r : Site g.count, w (g.assemble (o,r)) := by
  exact Fintype.sum_equiv (actualAuthorRatioParentFiber432 g o).symm
    (fun r => w (g.assemble (o,r))) (fun x => w x.val)
    (fun _ => rfl) |>.symm

end YM.Lattice
