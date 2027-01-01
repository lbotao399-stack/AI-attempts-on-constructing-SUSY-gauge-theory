import LatticeCharacter.Colour
import LatticeGap.Checks.Dim

/-! At weight at most seven, the axial character on odd labels is i times the lift of coordinate inversion. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
namespace LatticeCharacter

theorem raw_seven {P : Raw} (h : P ∈ rawDim 7) :
    defect (colours P) = 0 := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | smul _ _ _ h => rw [map_smul,map_smul,h,smul_zero]
  | mem x hx =>
    obtain ⟨l,h0,hw,rfl⟩ := hx
    match l,h0,hw with
    | [(x,a)],_,_ => rw [colour_one,map_zero]
    | [p,q],_,hh => rw [defect_colours,defect_pair p q hh,map_zero]
    | p :: q :: r :: l,_,hh =>
      have hp := p.1.three_le
      have hq := q.1.three_le
      have hr := r.1.three_le
      simp only [wordWeight,List.map_cons,List.sum_cons] at hh
      omega

theorem poly_seven {P : Raw} (h : P ∈ polyDim 7) :
    rawQuarter (P - par P) = Complex.I • inversion (P - par P) := by
  have e := raw_seven h.1
  have k : colours P = (4 : ℂ) • P := by
    simp only [colours,LinearMap.add_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,h.2]
    module
  rw [k,map_smul] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num))

def liftAll : Module.End ℂ Label := lquarter 3 2 * lquarter 3 2 * lquarter 1 0 * lquarter 1 0

theorem lift_all_mk (V : Label) (P : Raw) (e : V.val = classicalZero.mkQ P) :
    (liftAll V).val = classicalZero.mkQ (inversion P) := by
  simp only [liftAll,Module.End.mul_apply]
  exact lquarter_mk _ _ _ _ (lquarter_mk _ _ _ _ (lquarter_mk _ _ _ _ (lquarter_mk 1 0 V P e)))

theorem low_odd {V : Label} (h : V ∈ Label.dim 7) (e : lpar V = -V) :
    lQuarter V = Complex.I • liftAll V := by
  obtain ⟨P,hP,hq⟩ := h
  have k : lQuarter (V - lpar V) = Complex.I • liftAll (V - lpar V) := by
    have t : (V - lpar V).val = classicalZero.mkQ (P - par P) := by
      rw [Submodule.coe_sub,map_sub,← lpar_mk V P hq.symm,hq]; rfl
    apply Subtype.ext
    rw [Submodule.coe_smul,lQuarter_mk _ _ t,lift_all_mk _ _ t,poly_seven hP,map_smul]
  rw [e,sub_neg_eq_add,← two_smul ℂ,map_smul,map_smul,smul_comm Complex.I] at k
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) k

end LatticeCharacter

#print axioms LatticeCharacter.raw_seven
#print axioms LatticeCharacter.poly_seven
#print axioms LatticeCharacter.lift_all_mk
#print axioms LatticeCharacter.low_odd
