import ChargeLimit.OperatorEnergy
import ChargeLimit.GapCut

/-! The four charges cost at most one half power of
positive Euclidean time in the Gram norm. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

namespace Gaps
variable (b : Calculus G S q χ) (h : MatesOn G S q ⊤)
include b h

lemma Calculus.component (ht : 0 < t) (o : Bool) (i : Fin 2) (x : D) :
    heatEntry G S (variation q o i x) t ≤ 4 * Jets.moment G S (q.lower 3) t x := by
  rw [← b.energy h ht x]
  have hn := b.motion.heat_nonneg ht
  have a := hn (q.left 0 x)
  have c := hn (q.left 1 x)
  have d := hn (q.right 0 x)
  have e := hn (q.right 1 x)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> cases o <;>
    simp only [variation,cond_true,cond_false] <;>
    linarith only [a,c,d,e]

theorem Calculus.half_order (ht : 0 < t) (o : Bool) (i : Fin 2) (x : D) (C : Carrier G) :
    t * ‖C.eval (S t 0 (variation q o i x))‖^2 ≤
      2 * (‖C.eval x‖^2 - ‖C.eval (S t 0 x)‖^2) := by
  have hp := add_pos ht ht
  have he := b.shifts.energy C hp x (b.motion.heat_deriv hp x)
  rw [← C.square,← C.square,← C.square,b.shifts.collapse ht,b.shifts.collapse ht]
  have ha := mul_le_mul_of_nonneg_left (b.component h hp o i x) ht.le
  unfold heatEntry at he ha
  linarith only [he,ha]

theorem Calculus.regular (o : Bool) (i : Fin 2) : Regularized G S (variation q o i) := by
  intro t ht
  refine ⟨Real.sqrt (2/t),fun x => ?_⟩
  let C := b.gram.carrier
  rw [← C.length,← C.length,← sq_le_sq₀ (norm_nonneg _) (by positivity),
    mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm]
  linarith only [b.half_order h ht o i x C,sq_nonneg ‖C.eval (S t 0 x)‖]

theorem Calculus.pair (o : Bool) (i : Fin 2) :
    Paired G S (variation q o i) (variation q (!o) i) := by
  cases o
  · exact b.right h i
  · exact h.left i

theorem Calculus.maximal (o : Bool) (i : Fin 2) (C : Carrier G) :
    (C.op (variation q o i)).closure = (C.op (variation q (!o) i)).adjoint :=
  (b.pair h o i).maximal b.shifts C (b.regular h o i)

end Gaps
end ChargeLimit.Heat
