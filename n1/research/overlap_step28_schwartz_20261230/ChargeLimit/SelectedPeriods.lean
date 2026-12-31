import ChargeLimit.DeficitTail

/-! Quantitative selection at a single displacement. A further
cofinal extraction can preserve both bounds. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {B : ℕ → ℕ → Box a b}
variable {A : ℕ → ℕ → ℝ → Prop} {η K M : ℝ}

def Selected (B : ℕ → ℕ → Box a b) (x : ℝ) (i l : ℕ → ℕ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (B (i n) (l (i n))).deficit x ≤ R ∧
    ((n : ℝ)+1) * |(B (i n) (l (i n))).energy x| ≤ R

namespace Selected
variable {i l : ℕ → ℕ} (h : Selected B x i l)
include h

theorem energy : Tendsto (fun n => (B (i n) (l (i n))).energy x) atTop (𝓝 0) := by
  obtain ⟨R,_,hr⟩ := h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul R
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards with n
  rw [Real.norm_eq_abs,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact (hr n).2

theorem further {φ : ℕ → ℕ} (hφ : StrictMono φ) : Selected B x (i ∘ φ) l := by
  obtain ⟨R,hp,hr⟩ := h
  refine ⟨R,hp,fun n => ⟨(hr _).1,?_⟩⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (hφ.id_le n)) _) (abs_nonneg _)) (hr (φ n)).2

end Selected

def Box.cost (B : Box a b) (η : ℝ) (n : ℕ) (x : ℝ) :=
  ((n:ℝ)+1) * |B.energy x| + B.price η x ^ 2

lemma Box.cost_nonneg (B : Box a b) (η : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ B.cost η n x := by unfold cost; positivity

lemma Box.deficit_cost (B : Box a b) (h : 0 < η) (n : ℕ) (x : ℝ) :
    B.deficit x ≤ B.cost η n x / η := by
  rw [le_div_iff₀ h,mul_comm]
  have he : η * B.deficit x + 1 ≤ B.price η x := Real.add_one_le_exp _
  have hp : η * B.deficit x ≤ B.price η x ^ 2 := by
    nlinarith only [he,sq_nonneg (B.price η x-1),sq_nonneg (B.price η x)]
  exact hp.trans (le_add_of_nonneg_left (by positivity))

lemma selected_of_bounded (hp : 0 < η) (i l : ℕ → ℕ) {σ : ℕ → ℕ} (hs : StrictMono σ)
    (hc : BddAbove (range (fun n =>
      (B (i (σ n)) (l (i (σ n)))).cost η (σ n) x))) :
    Selected B x (i ∘ σ) l := by
  obtain ⟨C,hc⟩ := hc
  have hu (n) := hc (mem_range_self n)
  have hv := ((B _ _).cost_nonneg η _ x).trans (hu 0)
  refine ⟨max (C / η) C,hv.trans (le_max_right _ _),fun n => ⟨?_,?_⟩⟩
  · exact ((B _ _).deficit_cost hp (σ n) x).trans
      ((div_le_div_of_nonneg_right (hu n) hp.le).trans (le_max_left _ _))
  · refine le_trans ?_ ((hu n).trans (le_max_right _ _))
    refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr (hs.id_le n)) _) (abs_nonneg _)

end ChargeLimit.Selection
