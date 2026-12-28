import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# One low energy for a whole family of vacuum sectors

Use moving blocks of levels n,…,2n. In a block the sector may
depend on n, but is held fixed across all levels of that block.
This allows summation over disjoint spectral windows without
assuming uniform continuity of spectral measures at the cone.
-/
noncomputable section
open Real Filter Topology
namespace XuGap

def levelMean (f : ℕ → ℝ) (n : ℕ) :=
  (∑ k ∈ Finset.range (n+1), f (n+k)) / ((n:ℝ)+1)

theorem levelMean_const (c : ℝ) (n : ℕ) : levelMean (fun _ => c) n = c := by
  rw [levelMean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

theorem levelMean_add (f g : ℕ → ℝ) (n : ℕ) :
    levelMean (fun k => f k + g k) n = levelMean f n + levelMean g n := by
  simp only [levelMean,Finset.sum_add_distrib,add_div]

theorem levelMean_mul (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    levelMean (fun k => c * f k) n = c * levelMean f n := by
  simp only [levelMean,← Finset.mul_sum,mul_div_assoc]

theorem levelMean_le {f g : ℕ → ℝ} {n : ℕ} (h : ∀ j ≥ n, j ≤ 2*n → f j ≤ g j) :
    levelMean f n ≤ levelMean g n := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (n:ℝ)+1)
  apply Finset.sum_le_sum
  intro k hk
  have := Finset.mem_range.mp hk
  exact h _ (by omega) (by omega)

theorem levelMean_nonneg {f : ℕ → ℝ} (n : ℕ) (h : ∀ k, 0 ≤ f k) :
    0 ≤ levelMean f n := by
  rw [← levelMean_const 0 n]
  exact levelMean_le (fun j _ _ => h j)

theorem levelMean_choose (f : ℕ → ℝ) (n : ℕ) {r : ℝ} (h : levelMean f n < r) :
    ∃ j, n ≤ j ∧ j ≤ 2*n ∧ f j < r := by
  by_contra! hn
  exact (not_le_of_gt h) ((levelMean_const r n).symm.le.trans (levelMean_le hn))

variable {Λ : Type*} {f g : Λ → ℕ → ℝ}

/-- Convergence for arbitrary choices of one sector per block. -/
def MeanSmall (f : Λ → ℕ → ℝ) : Prop :=
  (∀ l k, 0 ≤ f l k) ∧
    ∀ l : ℕ → Λ, Tendsto (fun n => levelMean (f (l n)) n) atTop (𝓝 0)

theorem meanSmall_zero : MeanSmall (fun (_ : Λ) (_ : ℕ) => (0:ℝ)) :=
  ⟨fun _ _ => le_rfl,fun _ => by simp [levelMean_const]⟩

theorem MeanSmall.add (hf : MeanSmall f) (hg : MeanSmall g) :
    MeanSmall (fun l k => f l k + g l k) := by
  refine ⟨fun l k => add_nonneg (hf.1 l k) (hg.1 l k),fun l => ?_⟩
  simpa only [levelMean_add,zero_add] using (hf.2 l).add (hg.2 l)

theorem MeanSmall.mul (hf : MeanSmall f) {c : ℝ} (hc : 0 ≤ c) :
    MeanSmall (fun l k => c * f l k) := by
  refine ⟨fun l k => mul_nonneg hc (hf.1 l k),fun l => ?_⟩
  simp only [levelMean_mul]
  simpa only [mul_zero] using (hf.2 l).const_mul c

theorem MeanSmall.compare (hf : ∀ l k, 0 ≤ f l k) (hg : MeanSmall g)
    (h : ∀ᶠ k in atTop, ∀ l, f l k ≤ g l k) : MeanSmall f := by
  refine ⟨hf,fun l => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg.2 l)
    (Eventually.of_forall fun n => levelMean_nonneg n (hf (l n))) ?_
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop k] with n hn
  exact levelMean_le (fun j hj _ => hk j (hn.trans hj) _)

theorem MeanSmall.approx (hf : ∀ l k, 0 ≤ f l k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : Λ → ℕ → ℝ, MeanSmall g ∧
      ∀ᶠ k in atTop, ∀ l, f l k ≤ ε + g l k) : MeanSmall f := by
  refine ⟨hf,fun l => tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (levelMean_nonneg n (hf (l n)))
  intro a ha
  obtain ⟨g,hg,h⟩ := h _ (half_pos ha)
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop k,(hg.2 l).eventually (gt_mem_nhds (half_pos ha))]
    with n hn h'
  have e : levelMean (f (l n)) n ≤ levelMean (fun j => a/2+g (l n) j) n :=
    levelMean_le (fun j hj _ => hk j (hn.trans hj) _)
  rw [levelMean_add (fun _ => a/2) (g (l n)),levelMean_const] at e
  exact e.trans_lt ((add_lt_add_left h' _).trans_eq (add_halves a))

theorem MeanSmall.of_square (hf : ∀ l k, 0 ≤ f l k)
    (h : MeanSmall (fun l k => (f l k)^2)) : MeanSmall f := by
  apply MeanSmall.approx hf
  intro ε he
  refine ⟨_,h.mul (inv_pos.mpr he).le,Eventually.of_forall fun k l => ?_⟩
  rw [inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ he]
  nlinarith [sq_nonneg (f l k - ε)]

theorem meanSmall_sum {I : Type*} (s : Finset I) (g : I → Λ → ℕ → ℝ)
    (h : ∀ i ∈ s, MeanSmall (g i)) : MeanSmall (fun l k => ∑ i ∈ s, g i l k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (meanSmall_zero (Λ := Λ))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))

#print axioms XuGap.levelMean_const
#print axioms XuGap.levelMean_add
#print axioms XuGap.levelMean_mul
#print axioms XuGap.levelMean_le
#print axioms XuGap.levelMean_nonneg
#print axioms XuGap.levelMean_choose
#print axioms XuGap.meanSmall_zero
#print axioms XuGap.MeanSmall.add
#print axioms XuGap.MeanSmall.mul
#print axioms XuGap.MeanSmall.compare
#print axioms XuGap.MeanSmall.approx
#print axioms XuGap.MeanSmall.of_square
#print axioms XuGap.meanSmall_sum
end XuGap
