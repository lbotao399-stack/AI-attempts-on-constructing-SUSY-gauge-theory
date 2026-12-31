import CanonicalBlocks.Letter

/-! Represent one input exterior algebra by its ordered Wick operators on the complete slot space. Only contractions within that list need to be alternating. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open CanonicalBlocks ActualWickOrderedRecords851
variable {S T : Type} [DecidableEq S] [DecidableEq T]
    (slot : S → T) (c : T → T → ℂ)
    (skew : ∀ i j, c (slot i) (slot j) + c (slot j) (slot i) = 0)

def field := Finsupp.linearCombination ℂ (op c ∘ slot)

omit [DecidableEq S] in
include skew in
theorem field_anti (v w : S →₀ ℂ) :
    field slot c v * field slot c w + field slot c w * field slot c v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,add_mul,mul_add,add_add_add_comm,hx,hy,add_zero]
  | single i a =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,mul_add,add_mul,add_add_add_comm,hx,hy,add_zero]
    | single j b =>
      have e := anti c (slot i) (slot j)
      rw [skew,zero_smul] at e
      simp only [field,Finsupp.linearCombination_single,Function.comp_apply,
        smul_mul_assoc,mul_smul_comm]
      rw [smul_comm b a,← smul_add,← smul_add,e,smul_zero,smul_zero]

omit [DecidableEq S] in
include skew in
theorem field_zero (v : S →₀ ℂ) : field slot c v * field slot c v = 0 := by
  have e := field_anti slot c skew v v
  rw [← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

def wick : space S →ₐ[ℂ] Module.End ℂ (space T) :=
  ExteriorAlgebra.lift ℂ ⟨field slot c,field_zero slot c skew⟩

def wedge (l : List S) : space S :=
  (l.map (fun i => ExteriorAlgebra.ι ℂ (signedBasis S i))).prod

theorem wick_word (l : List S) :
    wick slot c skew (wedge l) = ops c (l.map slot) := by
  induction l with
  | nil => exact map_one (wick slot c skew)
  | cons i l ih =>
    have e : wick slot c skew (ExteriorAlgebra.ι ℂ (signedBasis S i)) = op c (slot i) := by
      rw [wick,ExteriorAlgebra.lift_ι_apply,field,signedBasis,
        Finsupp.linearCombination_single,one_smul]
      rfl
    rw [wedge,List.map_cons,List.prod_cons,map_mul,e,← wedge,ih]
    rfl

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.field
#print axioms XuGap.ConnectedGas.field_anti
#print axioms XuGap.ConnectedGas.field_zero
#print axioms XuGap.ConnectedGas.wick
#print axioms XuGap.ConnectedGas.wedge
#print axioms XuGap.ConnectedGas.wick_word
