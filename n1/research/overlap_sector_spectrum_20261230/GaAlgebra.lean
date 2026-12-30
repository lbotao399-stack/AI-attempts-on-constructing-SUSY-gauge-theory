import GaAct
import GaLaws

/-!
# Conjugation is an isometric star automorphism of bounded operators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem act_one (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) : act T G 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [apply_act,ContinuousLinearMap.one_apply,G.apply_symm_apply,ContinuousLinearMap.one_apply]

theorem act_mul (T : Theory) (G : T.H ≃ₗᵢ[ℂ] T.H) (B C : T.H →L[ℂ] T.H) :
    act T G (B * C) = act T G B * act T G C := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := G.surjective v
  rw [conjugate,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,conjugate,conjugate]

theorem automorphism : AutomorphismClaim := by
  intro T G
  have l : Function.LeftInverse (act T G.symm) (act T G) := inverse T G
  have r : Function.RightInverse (act T G.symm) (act T G) :=
    fun A => by simpa only [G.symm_symm] using inverse T G.symm A
  refine ⟨⟨l.injective,r.surjective⟩,act_one T G,fun B C c => ⟨?_,?_,
    act_mul T G B C,star_act T G B,?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [apply_act,ContinuousLinearMap.add_apply,map_add,ContinuousLinearMap.add_apply,
      apply_act,apply_act]
  · apply ContinuousLinearMap.ext
    intro v
    rw [apply_act,ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply,apply_act]
  · apply le_antisymm (norm_act_le T G B)
    have e := norm_act_le T G.symm (act T G B)
    rwa [inverse] at e

#print axioms SectorSymmetry.act_one
#print axioms SectorSymmetry.act_mul
#print axioms SectorSymmetry.automorphism
end SectorSymmetry
