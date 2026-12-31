import HeldChart.Compose

/-! Pair a varying array with a fixed one at no cost. Subtracting the stationary mean adds the two rates. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open WickJets
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {t D C : ℝ} {f : E → F} {l : F → G}

theorem speed.linear (p : speed K x t D f) (L : F →L[ℝ] G) (h : ‖L‖ ≤ 1) :
    speed K x t D (L ∘ f) := by
  refine ⟨L.contDiff.comp p.1,fun k lo hi => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  exact (L.norm_iteratedFDeriv_comp_left p.1.contDiffAt hn).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (p.2 k lo hi))

theorem speed.add_const (p : speed K x t D f) (b : F) :
    speed K x t D (fun w => b + f w) := by
  refine ⟨contDiff_const.add p.1,fun k lo hi => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  have e : (fun w => b + f w) = (fun _ => b) + f := rfl
  rw [e,iteratedFDeriv_add contDiff_const (p.1.of_le hn)]
  simpa only [Pi.add_apply,iteratedFDeriv_const_of_ne (by omega : k ≠ 0),Pi.zero_apply,zero_add]
    using p.2 k lo hi

theorem speed.pair (p : speed K x t D f) (b : G) :
    speed K x t D (fun w => (b,f w)) := by
  let L := ContinuousLinearMap.inr ℝ G F
  have h : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun z => ?_
    simp [L, Prod.norm_def]
  have e : (fun w => (b,f w)) = (fun w => (b,0) + (L ∘ f) w) := by
    funext w
    simp [L]
  rw [e]
  exact (p.linear L h).add_const _

theorem speed.sub {B : ℝ} {v : E → F} (p : speed K x t D f) (q : speed K x t B v)
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    speed K x t (D+B) (fun w => f w-v w) := by
  refine ⟨p.1.sub q.1,fun k lo hi => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  have e : (fun w => f w-v w) = f-v := rfl
  rw [e,iteratedFDeriv_sub (p.1.of_le hn) (q.1.of_le hn),Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (p.2 k lo hi) (q.2 k lo hi)).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (le_add_of_nonneg_right hb) n) hd)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (le_add_of_nonneg_left hd) n) hb)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.speed.linear
#print axioms XuGap.HeldChart.speed.add_const
#print axioms XuGap.HeldChart.speed.pair
#print axioms XuGap.HeldChart.speed.sub
