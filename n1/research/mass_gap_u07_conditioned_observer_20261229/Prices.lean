import PairObserver.Payment
import PairObserver.Tail

/-! The sum over all occupied labels includes singular histories, with their original zero weight. -/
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
variable {L μ : Type} [DecidableEq L] [Fintype L] [Fintype μ]
  {p : Finset L → ℝ} {R : ℝ}
  {w : Finset L → μ → ℝ} (C : Catalog K p m R)

structure Chart (E : Resolution ι σ) (C : Catalog K p m R)
    (H : Matrix ι ι ℂ) (W : Matrix γ ι ℂ) (Z : Matrix ι γ ℂ)
    (u V : ℝ) (w : Finset L → μ → ℝ) where
  cut : Cut E K H u
  view : ‖residual H Z W‖ ≤ 1
  row : ∀ I, 0 < p I → RowBound K H (C.U I) V
  pos : ∀ I j, 0 ≤ w I j
  fresh : ∀ I, 0 < p I → Nonempty (Additions (C.cell I) W (p I) (w I))

omit [Fintype L] in
theorem Chart.each (Q : Chart E C H W Z u V w) (I : Finset L) :
    p I * m * variation E (outside (residual H Z W) (C.cell I)) x y ^ 2 ≤
    12 * (‖x‖*‖y‖)^2 * pay (1+‖Z‖*hs W) ‖Z‖ u V (p I*m)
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
  exact pay_remainder E x y Q.cut (Q.row I t) Q.view C.mass C.mirror t old add

theorem aggregate (p : Finset L → ℝ) (pos : ∀ I, 0 ≤ p I) (b : Bool)
    (w : Finset L → ℝ) (a z : ℝ) :
    ∑ I ∈ classOfSize L b, pay a z u V (p I*m) (∑ i ∈ I, p (I.erase i)) (w I) ≤
      pay a z u V (m * total p b) (Fintype.card L * total p (!b))
        (∑ I ∈ classOfSize L b, w I) := by
  simp only [pay,total,sum_add_distrib,← mul_sum,← sum_mul]
  rw [mul_comm _ m]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (counted p b pos) (by positivity))) (sq_nonneg _)) le_rfl

def extras (b : Bool) (w : Finset L → μ → ℝ) :=
  ∑ I ∈ classOfSize L b, ∑ j, w I j

theorem Chart.payment (Q : Chart E C H W Z u V w) (b : Bool) :
    m * (∑ I ∈ classOfSize L b,
      p I * variation E (outside (residual H Z W) (C.cell I)) x y ^ 2) ≤
    12 * (‖x‖*‖y‖)^2 * pay (1+‖Z‖*hs W) ‖Z‖ u V (m * total p b)
      (Fintype.card L * total p (!b)) (extras b w) := by
  have a := sum_le_sum (s:=classOfSize L b) fun I _ => Chart.each E x y C Q I
  rw [← mul_sum] at a
  refine le_trans ?_ (a.trans
    (mul_le_mul_of_nonneg_left (aggregate p C.pos b (fun I => ∑ j, w I j) _ _) (by positivity)))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

#print axioms PairObserver.Chart
#print axioms PairObserver.Chart.each
#print axioms PairObserver.aggregate
#print axioms PairObserver.extras
#print axioms PairObserver.Chart.payment

end PairObserver
end
