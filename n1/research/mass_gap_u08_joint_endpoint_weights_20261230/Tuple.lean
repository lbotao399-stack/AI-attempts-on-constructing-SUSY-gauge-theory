import Endpoint.Lift

/-! Every product of endpoint heights appears once. The coordinates refer to positions. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}

def word (l : List α) (z : Fin l.length → σ) :=
  List.ofFn fun i => (l.get i,z i)

def weight (w : α → σ → ℝ) (l : List α) (z : Fin l.length → σ) :=
  ∏ i, w (l.get i) (z i)

omit [Fintype σ] in
theorem word_cons (a : α) (l : List α) (i : σ) (z : Fin l.length → σ) :
    word (a::l) (Fin.cons (α:=fun _ => σ) i z) = (a,i) :: word l z := by
  simp [word,List.ofFn_succ]

omit [Fintype σ] in
theorem weight_cons (a : α) (l : List α) (i : σ) (z : Fin l.length → σ) :
    weight w (a::l) (Fin.cons (α:=fun _ => σ) i z) = w a i * weight w l z := by
  simp [weight,Fin.prod_univ_succ]

theorem run_eq (l : List α) (g : List (α × σ) → ℝ) :
    run w l g = ∑ z, weight w l z * g (word l z) := by
  induction l generalizing g with
  | nil =>
    letI : Unique (Fin ([] : List α).length → σ) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩
    rw [run,Fintype.sum_unique]
    simp [weight,word]
  | cons a l ih =>
    let e := Fin.consEquiv (n:=l.length) (fun _ => σ)
    refine Eq.trans ?_ (e.sum_comp (fun z => weight w (a::l) z * g (word (a::l) z)))
    rw [Fintype.sum_prod_type,run]
    apply sum_congr rfl
    intro i _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro z _
    change _ = weight w (a::l) (Fin.cons (α:=fun _ => σ) i z) *
      g (word (a::l) (Fin.cons (α:=fun _ => σ) i z))
    rw [word_cons,weight_cons,mul_assoc]

#print axioms Endpoint.word
#print axioms Endpoint.weight
#print axioms Endpoint.word_cons
#print axioms Endpoint.weight_cons
#print axioms Endpoint.run_eq

end Endpoint
end
