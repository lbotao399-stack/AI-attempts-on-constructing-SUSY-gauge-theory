import RootedRatios.Rates

/-! One deleted site. The point tail sums all attached components at that site and the complementary partition is estimated only in smaller domains. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 (Site)
open IndependentRatios (Vacuum Inserted Separated)
open RatioGas (attached pointed volume)
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
    (D S : Finset (Site m)) (z : Site m)
    (b : Finset I → ℂ) {r : ℕ} {R : ℝ}
    (h : Vacuum A r 1 R b)

def Stable (D : Finset (Site m)) (R : ℝ) (b : Finset I → ℂ) : Prop :=
  total A D b ≠ 0 ∧ ∀ T : Finset (Site m),
    ‖total A (D ∪ T) b‖ ≤ Real.exp (2*R*T.card) * ‖total A D b‖ ∧
    ‖total A D b - total A (D ∪ T) b‖ ≤ (Real.exp (2*R*T.card)-1) * ‖total A D b‖

include h in
theorem one_site (k : Stable A (insert z D) R b) :
    ‖total A D b - total A (insert z D) b‖ ≤ R * ‖total A (insert z D) b‖ := by
  let E := insert z D
  have v := rest_sum A {z} D b b h.read (vac_sep A {z} b h.product) h.sum h.sum
  rw [h.zero,one_mul,Finset.union_singleton] at v
  have u := h.tail.2 z 0
  refine compare v (u.1.mul_right ‖total A E b‖) (fun t => ?_) ?_
  · by_cases n : t = ∅
    · simp [n,rest,pointed]
    by_cases a : attached A {z} t ∧ Disjoint D (t.biUnion A)
    · have j : 0+1 ≤ t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr n)
      rw [rest,if_neg n,row,if_pos a,pointed,if_pos ⟨a.1,j⟩,norm_mul]
      have e : D ∪ (t.biUnion A ∪ {z}) = E ∪ t.biUnion A := by
        ext i
        simp only [E,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
        tauto
      rw [e,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((k.2 _).1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (absorb h.small _)) (norm_nonneg _))) (norm_nonneg _)
    rw [rest,if_neg n,row,if_neg a,norm_zero]
    apply mul_nonneg _ (norm_nonneg _)
    unfold pointed
    split <;> positivity
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (by simpa using u.2) (norm_nonneg _)

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.Stable
#print axioms XuGap.RootedRatios.one_site
