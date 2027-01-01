import WeightTurn.Average
import LatticeCharacter.Reflection
import LatticeCharacter.Parity

/-! Keep the class when imposing the order-four axial symmetry. Its square has already been averaged. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

def partner (J : Label →ₗ[ℂ] Raw) : Label →ₗ[ℂ] Raw :=
  rawQuarter.toLinearMap.comp (J.comp (lQuarter.comp (lQuarter.comp lQuarter)))

theorem partner_at (J : Label →ₗ[ℂ] Raw) (V : Label) :
    partner J V = rawQuarter (J (lQuarter (lQuarter (lQuarter V)))) := rfl

theorem Section.partner {J : Label →ₗ[ℂ] Raw} (h : Section J) :
    Section (WeightTurn.partner J) := by
  intro V
  obtain ⟨u,p⟩ := h (lQuarter (lQuarter (lQuarter V)))
  obtain ⟨n,r⟩ := finite_poly p
  exact ⟨(congrArg Subtype.val (lQuarter_four V).symm).trans
    (lQuarter_mk _ _ u),Submodule.mem_iSup_of_mem n (rawQuarter_dim r)⟩

theorem equivariant : ∃ J, Section J ∧
    (∀ a V, J (lrefl a V) = Symmetry.refl a (J V)) ∧
    ∀ V, J (lQuarter V) = rawQuarter (J V) := by
  obtain ⟨J,h,r,p⟩ := reflected
  refine ⟨_, h.half h.partner,fun a V => ?_,fun V => ?_⟩
  · simp only [LinearMap.smul_apply,LinearMap.add_apply,partner_at,reflection,r,
      raw_reflection,map_smulₛₗ,map_add]
    simp [Complex.conj_ofNat]
  · have k : lpar (lQuarter (lQuarter (lQuarter V))) = lQuarter V := by
      rw [← LatticeCharacter.square,lQuarter_four]
    simp only [LinearMap.smul_apply,LinearMap.add_apply,partner_at,lQuarter_four,
      map_smul,map_add,raw_square,← p,k]
    rw [add_comm]

end WeightTurn

#print axioms WeightTurn.partner_at
#print axioms WeightTurn.Section.partner
#print axioms WeightTurn.equivariant
