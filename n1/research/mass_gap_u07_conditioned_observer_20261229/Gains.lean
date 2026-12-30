import PairObserver.Refined
import PairObserver.Prices

/-! Refined simultaneous displacement over either parity under the original weights. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ]
variable {H B : Matrix ι ι ℂ} {W : Matrix γ ι ℂ} {Z : Matrix ι γ ℂ}
  {u V : ℝ}
variable {L₀ M₀ : ℝ}
variable {L μ : Type} [DecidableEq L] [Fintype L] [Fintype μ]
  {p : Finset L → ℝ} {R : ℝ}
  {w : Finset L → μ → ℝ} (C : Catalog K p m R)

omit [Fintype L] in
theorem Chart.filtered_each (Q : Chart E C H W Z u V w)
    (F : ∀ I, 0 < p I → Filtered K H W (C.U I) L₀ M₀) (I : Finset L) :
    p I * m * variation E (outside (residual H Z W) (C.cell I)) x y ^ 2 ≤
    12 * (‖x‖*‖y‖)^2 * pay 1 ‖Z‖ (u+‖Z‖*L₀) (V+‖Z‖*M₀) (p I*m)
      (∑ i ∈ I, p (I.erase i)) (∑ j, w I j) := by
  rcases (C.pos I).eq_or_lt with t|t
  · rw [← t,zero_mul,zero_mul]
    unfold pay
    have i := sum_nonneg (s:=I) fun i _ => C.pos (I.erase i)
    have j := sum_nonneg (s:=univ) fun j _ => Q.pos I j
    positivity
  obtain ⟨old⟩ := C.old I t
  obtain ⟨add⟩ := Q.fresh I t
  rw [sum_subtype I (p := fun i => i ∈ I) (fun _ => Iff.rfl) (fun i => p (I.erase i))]
  apply quad_three (mul_pos t C.mass).le (var_nonneg _ _ _ _)
    (filtered_var E x y Q.cut (Q.row I t) (F I t) Q.view C.mass C.mirror old.left old.right)
  · rw [hs_sq]
    exact delete_price t _ old C.mirror
  rw [hs_sq]
  exact append_price t _ add old.left C.mirror

theorem Chart.refined (Q : Chart E C H W Z u V w)
    (F : ∀ I, 0 < p I → Filtered K H W (C.U I) L₀ M₀) (b : Bool) :
    m * (∑ I ∈ classOfSize L b,
      p I * variation E (outside (residual H Z W) (C.cell I)) x y ^ 2) ≤
    12 * (‖x‖*‖y‖)^2 * pay 1 ‖Z‖ (u+‖Z‖*L₀) (V+‖Z‖*M₀) (m * total p b)
      (Fintype.card L * total p (!b)) (extras b w) := by
  have a := sum_le_sum (s:=classOfSize L b) fun I _ => Chart.filtered_each E x y C Q F I
  rw [← mul_sum] at a
  refine le_trans ?_ (a.trans
    (mul_le_mul_of_nonneg_left (aggregate p C.pos b (fun I => ∑ j, w I j) _ _) (by positivity)))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

#print axioms PairObserver.Chart.filtered_each
#print axioms PairObserver.Chart.refined

end PairObserver
end
