import PairObserver.Gains
import PairObserver.Uniform

/-! One common budget without any unfiltered norm of the new observation. -/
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


omit [DecidableEq ι] [DecidableEq γ] in
theorem Filtered.increase {L₁ M₁ : ℝ} (F : Filtered K H W U L₀ M₀)
    (d : L₀ ≤ L₁) (e : M₀ ≤ M₁) : Filtered K H W U L₁ M₁ :=
  ⟨⟨F.left.direct.trans d,F.left.mixed.trans e⟩,⟨F.right.direct.trans d,F.right.mixed.trans e⟩⟩

omit [Fintype L] in
theorem Chart.transplant (Q : Chart E C H W Z u V w)
    (s₁ : H*K = K*H) (s₂ : H*Kᴴ = Kᴴ*H)
    (T : Matrix γ ι ℂ) (d : hs T*u + hs ((W-T)*K) ≤ L₀)
    (e : ‖T‖*V + hs ((W-T)*K)*R ≤ M₀)
    (I : Finset L) (h : 0 < p I) : Filtered K H W (C.U I) L₀ M₀ := by
  refine Filtered.increase
    (Filtered.via E (W:=W) Q.cut (Q.row I h) s₁ s₂ C.mass C.mirror T) d ?_
  exact le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (C.cap I) (hs_nonneg _))) e

theorem pay_columns {z z' u' V' t D Y : ℝ}
    (ha : 0 ≤ u) (hb : 0 ≤ V) (hz : 0 ≤ z) (h : u ≤ u') (k : V ≤ V') (j : z ≤ z')
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hy : 0 ≤ Y) :
    pay 1 z u V t D Y ≤ pay 1 z' u' V' t D Y := by
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) ht)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb k 2) (by positivity)) hd)) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz j 2) (by positivity)) hy)

variable {v : Finset L → ℝ} {z s u' V' : ℝ}

theorem Chart.common (Q : Chart E C H W Z u V w)
    (F : ∀ I, 0 < p I → Filtered K H W (C.U I) L₀ M₀)
    (hu : 0 ≤ u) (hv : 0 ≤ V) (ha : 0 ≤ L₀) (hc : 0 ≤ M₀)
    (d : u+‖Z‖*L₀ ≤ u') (e : V+‖Z‖*M₀ ≤ V') (k : ‖Z‖ ≤ z)
    (l : ‖x‖*‖y‖ ≤ s) (b : Bool)
    (f : ∀ I ∈ classOfSize L b, 0 < p I →
      |v I| ≤ variation E (outside (residual H Z W) (C.cell I)) x y) :
    m * sumSq b p v ≤
    12 * s^2 * pay 1 z u' V' (m * total p b)
      (Fintype.card L * total p (!b)) (extras b w) := by
  have ht := mul_nonneg C.mass.le (total_pos C.pos b)
  have hd := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card L)) (total_pos C.pos (!b))
  have hw : 0 ≤ extras b w := sum_nonneg fun I _ => sum_nonneg fun j _ => Q.pos I j
  refine le_trans ?_ ((Chart.refined E x y C Q F b).trans ?_)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun I hi => ?_) C.mass.le
    rcases (C.pos I).eq_or_lt with t|t
    · rw [← t,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ t.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (f I hi t) 2
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (by positivity))
    (pay_columns (by positivity) (by positivity) (norm_nonneg _) d e k ht hd hw)
    (by unfold pay; positivity) (by positivity)

#print axioms PairObserver.Filtered.increase
#print axioms PairObserver.Chart.transplant
#print axioms PairObserver.pay_columns
#print axioms PairObserver.Chart.common

end PairObserver
end
