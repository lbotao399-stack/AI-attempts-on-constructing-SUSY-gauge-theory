import YM.CF.Gall.Penn
set_option autoImplicit false
noncomputable section
namespace YM.CF.Gall
open Fock Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
variable {n:Type*} [LinearOrder n] [Fintype n]
  {p q:Wave n} {k d T:ℝ} {A:FC n}
/-- Extend the *actual* universal ordered coordinate-word receiver,
not the narrower interpolated Opt. -/
lemma Yep.finite_words {I:Type*} (S:Finset I) (c:I→ℂ)
    (w:I→List (WordX n)) (h:Yep k p q d) (hd:0≤d) :
    ‖inner ℂ p (acts (∑ i∈S,c i • rollC pack (w i)) q)‖
      ≤ d * ∑ i∈S, ‖c i‖ * costs k (w i) := by
  rw [act_sum]
  simp only [act_smul,inner_sum,inner_smul_right]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_comm d]
  calc
    _ ≤ ‖c i‖ * (d * costs k (w i)) :=
      mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ = _ := by ring

/-- The genuine no-flags ridge Pays acts on the actual cab Yep.
Rejoin the base vector to recover the whole source, not only the
difference bound proved for the original Opt. -/
lemma Yep.with_mile (pA:Pays k (A-1) T) (h:Yep k p q d) (hd:0≤d) :
    Yep k p (acts A q) ((1+T)*d) := by
  have hf := pA.2 p q d hd h
  have hg := hf.join h
  rw [show acts (A-1) q+q=acts A q from by rw [act_sub,act_one,sub_add_cancel],
    show T*d+d=(1+T)*d by ring] at hg
  exact hg
end YM.CF.Gall
