import PairObserver.JointCost
import PairObserver.Uniform

/-! The square is taken before averaging over history or occupied labels. -/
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
variable {f : σ → ℝ} (A : Cut E K (diagonal E f) u)

include A

theorem Catalog.joint (hf : ∀ i, 0 ≤ f i) (b : Bool)
    (B : ∀ I, 0 < p I → RowBound K (diagonal E f) (C.U I) V)
    {s : ℝ} (l : ‖x‖ * ‖y‖ ≤ s) {v : Finset L → ℝ}
    (hv : ∀ I ∈ classOfSize L b, 0 < p I →
      |v I| ≤ weightedVariation E (C.cell I) x y f) :
    m * sumSq b p v ≤ 8 * s^2 *
      (u^2 * (m * total p b) + 2*V^2 * (Fintype.card L * total p (!b))) := by
  have w (I) := Catalog.joint_each E x y C A hf I (B I)
  have a := sum_le_sum (s:=classOfSize L b) fun I _ => w I
  rw [← mul_sum, sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,mul_comm _ m] at a
  refine le_trans ?_ (a.trans ?_)
  · unfold sumSq
    rw [mul_sum]
    apply sum_le_sum
    intro I h
    rw [← mul_assoc,mul_comm m]
    rcases (C.pos I).eq_or_lt with t|t
    · simp only [← t,zero_mul,le_refl]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos t C.mass).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv I h t) 2
  have r := sum_nonneg (s:=classOfSize L b) (fun I _ =>
    sum_nonneg (s:=I) (fun i _ => C.pos (I.erase i)))
  have t := C.mass
  have q := sum_nonneg (s:=classOfSize L b) (fun I _ => C.pos I)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) l 2) (by positivity))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (counted p b C.pos) (by positivity)))
    (by positivity) (by positivity)

#print axioms PairObserver.Catalog.joint

end PairObserver
end
