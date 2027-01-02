import Paper.Grassmann
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module CliffordAlgebra
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma gen_swap (p q : n) : (gen p : Grass n)*gen q=-(gen q*gen p) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma gen_sq (p : n) : (gen p : Grass n)*gen p=0 := ExteriorAlgebra.ι_sq_zero _
/-- The ordered product of generators. -/
def word (l : List n) : Grass n := (l.map gen).prod
lemma word_append (l k : List n) : word (l++k)=word l*word k := by simp [word]
lemma word_single (p : n) : word [p]=(gen p : Grass n) := by simp [word]
lemma word_swap (p : n) (l : List n) : word l*gen p=(-1:ℂ)^l.length • (gen p*word l) := by
  induction l with
  | nil => simp [word]
  | cons q l ih =>
    have e : word (q::l)=gen q*word l := by simp [word]
    rw [e,mul_assoc,ih,mul_smul_comm,← mul_assoc,gen_swap q p,List.length_cons,pow_succ,mul_neg_one,neg_smul,neg_mul,smul_neg,mul_assoc]
lemma word_kill {p : n} {l : List n} (h : p ∈ l) : word l*gen p=0 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  have e : word (a++p::b)=word a*(gen p*word b) := by simp [word]
  rw [e,mul_assoc,mul_assoc,word_swap,mul_smul_comm,← mul_assoc (gen p),gen_sq,zero_mul,smul_zero,mul_zero]
end
end Paper
