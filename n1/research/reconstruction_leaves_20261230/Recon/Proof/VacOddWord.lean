import Recon.Proof.VacTools
/-! Node `OddWord`: the rotation by `2π` fixes the vacuum and multiplies a product with an odd number of odd fields by `-1`. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac
namespace Odd
variable {T : Theory}

/-- The rotation by `2π` passes a word and puts the parity on each label. -/
theorem turn (r : Relativity T) (l : Word T.L) (v : T.U.smooth) :
    T.U.lor (-1) (wop T l v) = (wop T (flipW l) ⟨T.U.lor (-1) v, PoincareRep.lor_mem v.2 (-1)⟩ : T.H) := by
  induction l with
  | nil => simp [wop, flipW]
  | cons p l ih =>
    have e := r.field_lor p.1 (-1) (-1) p.2 p.2 (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun x => by rw [GoT.lorentz_neg_one]) (wop T l v)
    rw [wop_cons, Module.End.mul_apply, e]
    have s : (⟨T.U.lor (-1) (wop T l v : T.H), PoincareRep.lor_mem (wop T l v).2 (-1)⟩ : T.U.smooth) =
        wop T (flipW l) ⟨T.U.lor (-1) v, PoincareRep.lor_mem v.2 (-1)⟩ := Subtype.ext ih
    rw [s, show flipW (p :: l) = (T.par p.1, p.2) :: flipW l from rfl, wop_cons, Module.End.mul_apply]
    rfl

end Odd

theorem oddWord : OddWord := by
  intro T _ r l h
  have o : (⟨T.U.lor (-1) (T.Ω : T.H), PoincareRep.lor_mem T.Ω.2 (-1)⟩ : T.U.smooth) = T.Ω := Subtype.ext (r.vacuum_lor (-1))
  have t := Odd.turn r l T.Ω
  rw [o, flip h] at t
  have e : ⟪(T.Ω : T.H), (wop T l T.Ω : T.H)⟫_ℂ = -⟪(T.Ω : T.H), (wop T l T.Ω : T.H)⟫_ℂ := by
    conv_lhs => rw [← (T.U.lor (-1)).inner_map_map, r.vacuum_lor, t]
    simp [inner_neg_right]
  exact self_eq_neg ℂ ℂ |>.1 e

example : OddWord := oddWord

end Recon.Vac
