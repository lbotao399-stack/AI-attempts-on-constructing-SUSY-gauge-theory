import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace ActualQuarterCayleyAlgebraLite
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def plus (y z : ι→H) (i : ι) : H := z i+I•y i
def minus (y z : ι→H) (i : ι) : H := z i-I•y i

theorem cayley_gram (y z : ι→H)
    (h : ∀ i j, ⟪y i,z j⟫_ℂ=⟪z i,y j⟫_ℂ) (i j : ι) :
    ⟪plus y z i,plus y z j⟫_ℂ=⟪minus y z i,minus y z j⟫_ℂ := by
  simp only [plus,minus,sub_eq_add_neg,←neg_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,map_neg,Complex.conj_I]
  rw [h i j]
  ring

theorem cayley_test (y z : ι→H) (u v : H)
    (h : ∀ i,⟪u,z i⟫_ℂ=⟪v,y i⟫_ℂ) (i:ι) :
    ⟪v+I•u,plus y z i⟫_ℂ=⟪v-I•u,minus y z i⟫_ℂ := by
  simp only [plus,minus,sub_eq_add_neg,←neg_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,map_neg,Complex.conj_I]
  rw [h i]
  ring

theorem cayley_inner (u v s t : H)
    (h : ⟪v+I•u,t+I•s⟫_ℂ=⟪v-I•u,t-I•s⟫_ℂ) :
    ⟪u,t⟫_ℂ=⟪v,s⟫_ℂ := by
  simp only [sub_eq_add_neg,←neg_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,map_neg,Complex.conj_I] at h
  have he : (2:ℂ)*I*(⟪u,t⟫_ℂ-⟪v,s⟫_ℂ)=0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) Complex.I_ne_zero))

-- Smallest donor-independent endpoint: U is the actual unitary
-- produced by Recon.unitaryOfGram from equal Gram and dense spans,
-- not an extra physical assumption.
theorem cayley_pair_of_unitary (y z : ι→H)
    (d : Dense (Submodule.span ℂ (Set.range (minus y z)) : Set H))
    (U : H≃ₗᵢ[ℂ]H) (hU : ∀i,U (plus y z i)=minus y z i)
    (u v s t : H)
    (hu : ∀i,⟪u,z i⟫_ℂ=⟪v,y i⟫_ℂ)
    (hs : ∀i,⟪s,z i⟫_ℂ=⟪t,y i⟫_ℂ) :
    ⟪u,t⟫_ℂ=⟪v,s⟫_ℂ := by
  have adj (a b : H) (ha : ∀i,⟪a,z i⟫_ℂ=⟪b,y i⟫_ℂ) :
      U (b+I•a)=b-I•a := by
    refine d.eq_of_inner_left (𝕜:=ℂ) fun x hx=>?_
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      calc
        ⟪U (b+I•a),minus y z i⟫_ℂ =
            ⟪U (b+I•a),U (plus y z i)⟫_ℂ := by rw [hU]
        _ = ⟪b+I•a,plus y z i⟫_ℂ := U.inner_map_map _ _
        _ = ⟪b-I•a,minus y z i⟫_ℂ := cayley_test y z a b ha i
    | zero=>simp
    | add x w _ _ hx hw=>rw [inner_add_right,inner_add_right,hx,hw]
    | smul c x _ hx=>rw [inner_smul_right,inner_smul_right,hx]
  apply cayley_inner u v s t
  rw [←adj u v hu,←adj s t hs,U.inner_map_map]
end ActualQuarterCayleyAlgebraLite
#print axioms ActualQuarterCayleyAlgebraLite.cayley_gram
#print axioms ActualQuarterCayleyAlgebraLite.cayley_pair_of_unitary
