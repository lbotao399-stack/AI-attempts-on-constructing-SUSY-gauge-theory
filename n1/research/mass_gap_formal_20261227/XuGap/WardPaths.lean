import Mathlib.Analysis.Complex.Basic

/-!
# Comparing two finite lists of separated tests

The chain may be chosen separately at each fixed collision scale.
No uniform bound on its length is needed.
-/
noncomputable section
open Filter Topology Finset
namespace XuGap
variable {β L I J : Type} {p : Filter β} {R : L → L → Prop}
    {S : β → L → ℂ}

def WardEdges (p : Filter β) (S : β → L → ℂ) (R : L → L → Prop) :=
  ∀ a b, R a b → Tendsto (fun n => S n a - S n b) p (𝓝 0)

theorem WardEdges.chain (h : WardEdges p S R) {a b : L} (k : Relation.EqvGen R a b) :
    Tendsto (fun n => S n a - S n b) p (𝓝 0) := by
  induction k with
  | rel a b e => exact h a b e
  | refl a => simp only [sub_self]; exact tendsto_const_nhds
  | symm a b _ ih => simpa only [neg_sub,neg_zero] using ih.neg
  | trans a b c _ _ ih jh => simpa only [sub_add_sub_cancel,add_zero] using ih.add jh

def pairAverage [Fintype I] (S : β → L → ℂ) (a : I → L) (w : I → ℂ) (n : β) :=
  ∑ i, w i * S n (a i)

theorem WardEdges.average [Fintype I] (h : WardEdges p S R)
    {a : I → L} {w : I → ℂ} {z : L} (total : ∑ i, w i = 1)
    (g : ∀ i, Relation.EqvGen R (a i) z) :
    Tendsto (fun n => pairAverage S a w n - S n z) p (𝓝 0) := by
  have k : Tendsto (fun n => ∑ i, w i * (S n (a i) - S n z)) p (𝓝 (∑ _i : I, (0:ℂ))) := by
    apply tendsto_finset_sum
    intro i _
    simpa only [mul_zero] using (h.chain (g i)).const_mul (w i)
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul,sum_const_zero,
    pairAverage] using k

theorem WardEdges.compare [Fintype I] [Fintype J] (h : WardEdges p S R)
    {a : I → L} {w : I → ℂ} {b : J → L} {t : J → ℂ} {z : L}
    (u : ∑ i, w i = 1) (v : ∑ j, t j = 1)
    (g : ∀ i, Relation.EqvGen R (a i) z) (e : ∀ j, Relation.EqvGen R (b j) z) :
    Tendsto (fun n => pairAverage S a w n - pairAverage S b t n) p (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right,sub_zero] using (h.average u g).sub (h.average v e)

#print axioms XuGap.WardEdges.chain
#print axioms XuGap.WardEdges.average
#print axioms XuGap.WardEdges.compare
end XuGap
