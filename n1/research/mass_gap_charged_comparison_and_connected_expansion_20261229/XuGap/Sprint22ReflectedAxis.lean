import XuGap.Sprint22SlabRun
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! One even circular axis of a heat comparison. A state contains the
whole ordered array with all physical data. The view retains only slab
labels. No value of the functional is attached to the view alone. -/
noncomputable section
namespace XuGap.Sprint22
open List Real

/-- The two half-reflections preserve total expected occupation. -/
theorem count_halves {β : Type*} (mass : β → ℕ) {x y z a c : List β}
    (hx : x ~r (a ++ c)) (hy : y ~r (a.reverse ++ a)) (hz : z ~r (c ++ c.reverse)) :
    2 * (x.map mass).sum = (y.map mass).sum + (z.map mass).sum := by
  rw [(hx.map mass).perm.sum_eq, (hy.map mass).perm.sum_eq, (hz.map mass).perm.sum_eq]
  simp only [map_append, map_reverse, sum_append, sum_reverse]
  omega

theorem scaled_subaverage {u v w K : ℝ} {a b c : ℕ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u ^ 2 ≤ v * w) (hc : 2 * a = b + c) :
    2 * (u * exp (-(K * a))) ≤ v * exp (-(K * b)) + w * exp (-(K * c)) := by
  have he : (exp (-(K * a))) ^ 2 = exp (-(K * b)) * exp (-(K * c)) := by
    have hn : 2 * (a : ℝ) = b + c := by exact_mod_cast hc
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    linear_combination -K * hn
  have hsq : (u * exp (-(K * a))) ^ 2 ≤
      (v * exp (-(K * b))) * (w * exp (-(K * c))) := by
    rw [mul_pow, he, mul_mul_mul_comm v]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hsum : 0 ≤ v * exp (-(K * b)) + w * exp (-(K * c)) := by positivity
  have hdiff := sq_nonneg (v * exp (-(K * b)) - w * exp (-(K * c)))
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (add_pos_of_pos_of_nonneg (hsum.trans_lt hbad) hsum)]

def Halves {α β : Type*} (m : ℕ) (view : α → List β) (read : α → ℝ) : Prop :=
  ∀ x (a c : List β), a.length = m → c.length = m → view x ~r (a ++ c) →
    ∃ y z, view y ~r (a.reverse ++ a) ∧ view z ~r (c ++ c.reverse) ∧
      read x ^ 2 ≤ read y * read z

/-- Any property of every slab individually is inherited when copying a
half. In later directions this will retain the earlier constant axes. -/
theorem reflected_axis {α β : Type*} {m : ℕ} (hm : 0 < m) {K U : ℝ} (hK : 0 ≤ K)
    (view : α → List β) (read : α → ℝ) (count : α → ℕ) (mass : β → ℕ)
    (hlen : ∀ x, (view x).length = 2 * m)
    (hcount : ∀ x, count x = ((view x).map mass).sum)
    (hpos : ∀ x, 0 ≤ read x) (hbound : ∀ x, read x ≤ U)
    (cut : Halves m view read) (P : β → Prop)
    (flat : ∀ x b, P b → view x ~r replicate (2 * m) b → read x ≤ exp (K * count x)) :
    ∀ x, (∀ b ∈ view x, P b) → read x ≤ exp (K * count x) := by
  let D := {x : α // ∀ b ∈ view x, P b}
  let W := fun x : D => read x.val * exp (-(K * count x.val))
  have he : ∀ x : D, W x ≤ 1 ↔ read x.val ≤ exp (K * count x.val) := by
    intro x
    unfold W
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
  intro x hx
  apply (he ⟨x,hx⟩).mp
  refine slab_maximum hm (fun x : D => view x.val) W (fun x => hlen x.val) ⟨U,?_⟩ ?_ ?_ ⟨x,hx⟩
  · intro x
    exact (mul_le_of_le_one_right (hpos x.val)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans (hbound x.val)
  · intro x b hb
    apply (he x).mpr
    exact flat x.val b (x.property b (hb.mem_iff.mpr (mem_replicate.mpr ⟨by omega,rfl⟩))) hb
  · intro x a c la lc ha
    obtain ⟨y,z,hy,hz,hh⟩ := cut x.val a c la lc ha
    have yy : ∀ b ∈ view y, P b := by
      intro b hb
      have := hy.mem_iff.mp hb
      simp only [mem_append, mem_reverse, or_self] at this
      exact x.property b (ha.mem_iff.mpr (mem_append.mpr (Or.inl this)))
    have zz : ∀ b ∈ view z, P b := by
      intro b hb
      have := hz.mem_iff.mp hb
      simp only [mem_append, mem_reverse, or_self] at this
      exact x.property b (ha.mem_iff.mpr (mem_append.mpr (Or.inr this)))
    refine ⟨⟨y,yy⟩,⟨z,zz⟩,hy,scaled_subaverage (hpos y) (hpos z) hh ?_⟩
    change 2 * count x.val = count y + count z
    rw [hcount, hcount, hcount]
    exact count_halves mass ha hy hz

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.count_halves
#print axioms XuGap.Sprint22.scaled_subaverage
#print axioms XuGap.Sprint22.reflected_axis
