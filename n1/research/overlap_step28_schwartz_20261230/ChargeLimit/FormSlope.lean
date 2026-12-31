import ChargeLimit.OperatorBound

/-! Opposite supporting-line inequality at an interior
time. The heat entries of the four variations together
give the sharp lower and upper bounds. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}



namespace ShiftLaw
variable (w : ShiftLaw G S) (C : Carrier G)
include w C
theorem loss_upper (hs : 0 < s) (ht : 0 < t) (x : D) {H : ℝ}
    (hd : HasDerivAt (heatEntry G S x) (-H) s) :
    heatEntry G S x s - heatEntry G S x (s+t) ≤ t * H := by
  let g := heatEntry G S x
  have hd' : HasDerivAt (fun r => g (s+t-r)) (- -H) t := by
    have h0 := hd.scomp_of_eq t ((hasDerivAt_id' t).const_sub (s+t)) (add_sub_cancel_right s t).symm
    rw [neg_smul,one_smul] at h0
    exact h0
  have ha : 2 * g (s+t-t/2) ≤ g (s+t) + g (s+t-t) := by
    rw [add_sub_cancel_right,show s+t-t/2 = (s+t+s)/2 by ring]
    exact w.midpoint C (add_pos hs ht) hs x
  have hb (r : ℝ) (hr : 0 < r) (_ : r < t) :
      2 * g (s+t-(t-r/2)) ≤ g (s+t-(t-r)) + g (s+t-t) := by
    rw [show s+t-(t-r/2) = (s+t-(t-r)+(s+t-t))/2 by ring]
    exact w.midpoint C (by linarith) (by linarith) x
  have he := energy_secant (g := fun r => g (s+t-r)) ht ha hb hd'
  rw [add_sub_cancel_right,mul_neg] at he
  exact neg_le_neg_iff.mp (by simpa only [neg_sub] using he)

end ShiftLaw

def quadratic {E : Type} [NormedAddCommGroup E] (v : Bool → Fin 2 → E) : ℝ :=
  ∑ i, (‖v false i‖ ^ 2 + ‖v true i‖ ^ 2)

namespace Gaps.Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
include b p

theorem quadratic_heat (ht : 0 < t) (C : Carrier G) (x : D) :
    quadratic (fun o i => C.eval (S t 0 (variation q o i x))) =
      4 * Jets.moment G S (q.lower 3) (t+t) x := by
  rw [← b.energy p (add_pos ht ht)]
  simp only [quadratic,Fin.sum_univ_two,variation,cond_false,cond_true,
    ← C.square,b.shifts.collapse ht,heatEntry]

theorem lower_word (ht : 0 < t) (C : Carrier G) (x : D) :
    t * quadratic (fun o i => C.eval (S t 0 (variation q o i x))) ≤
      2 * (‖C.eval x‖ ^ 2 - ‖C.eval (S t 0 x)‖ ^ 2) := by
  have hp := add_pos ht ht
  have he := b.shifts.energy C hp x (b.motion.heat_deriv hp x)
  rw [b.quadratic_heat p ht,← C.square,← C.square,b.shifts.collapse ht]
  unfold heatEntry at he
  linarith only [he]

theorem upper_word (hs : 0 < s) (ht : 0 < t) (C : Carrier G) (x : D) :
    2 * (‖C.eval (S s 0 x)‖ ^ 2 - ‖C.eval (S (s+t) 0 x)‖ ^ 2) ≤
      t * quadratic (fun o i => C.eval (S s 0 (variation q o i x))) := by
  have hp := add_pos hs hs
  have he := b.shifts.loss_upper C hp (add_pos ht ht) x (b.motion.heat_deriv hp x)
  rw [b.quadratic_heat p hs,← C.square,← C.square,b.shifts.collapse hs,
    b.shifts.collapse (add_pos hs ht),show s+t+(s+t)=s+s+(t+t) by ring]
  unfold heatEntry at he
  linarith only [he]

end Gaps.Calculus
end ChargeLimit.Heat
