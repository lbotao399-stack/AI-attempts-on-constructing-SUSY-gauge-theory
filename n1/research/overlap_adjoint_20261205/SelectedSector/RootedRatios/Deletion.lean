import RootedRatios.OneSite

/-! Downward induction over all subsets of the physical torus proves nonvanishing and two relative deletion estimates, including the empty domain. -/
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

include h in
theorem missing (k : ∀ E, D ⊂ E → Stable A E R b) (hz : z ∉ D) :
    total A D b ≠ 0 ∧
    ‖total A (insert z D) b‖ ≤ Real.exp (2*R) * ‖total A D b‖ ∧
    ‖total A D b - total A (insert z D) b‖ ≤ (Real.exp (2*R)-1) * ‖total A D b‖ := by
  have u := k _ (Finset.ssubset_insert hz)
  exact step h.positive (half h.positive h.small) u.1 (one_site A D z b h u)

include h in
theorem deletion (k : ∀ E, D ⊂ E → Stable A E R b) :
    ‖total A (D ∪ S) b‖ ≤ Real.exp (2*R*S.card) * ‖total A D b‖ ∧
    ‖total A D b - total A (D ∪ S) b‖ ≤ (Real.exp (2*R*S.card)-1) * ‖total A D b‖ := by
  by_cases e : S ⊆ D
  · rw [Finset.union_eq_left.mpr e,sub_self,norm_zero]
    have p := h.positive
    have q : 1 ≤ Real.exp (2*R*S.card) := Real.one_le_exp_iff.mpr (by positivity)
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) q,mul_nonneg (sub_nonneg.mpr q) (norm_nonneg _)⟩
  obtain ⟨x,hx,n⟩ := Finset.not_subset.mp e
  have u := (k _ (Finset.ssubset_insert n)).2 (S.erase x)
  have a := (missing A D x b h k n).2
  have j : D ∪ S = insert x D ∪ S.erase x := by
    rw [Finset.insert_union,← Finset.union_insert,Finset.insert_erase hx]
  have s : (S.card:ℝ) = ↑(S.erase x).card + 1 := by
    exact_mod_cast (Finset.card_erase_add_one hx).symm
  rw [j,s,mul_add,mul_one,Real.exp_add]
  constructor
  · rw [mul_assoc]
    exact u.1.trans (mul_le_mul_of_nonneg_left a.1 (Real.exp_nonneg _))
  have v : 0 ≤ Real.exp (2*R*(S.erase x).card) - 1 := by
    have pos := h.positive
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (total A (insert x D) b) _).trans ?_
  exact (add_le_add a.2 (u.2.trans (mul_le_mul_of_nonneg_left a.1 v))).trans_eq (by ring)

include h in
theorem stable : Stable A D R b := by
  refine Finset.strongDownwardInductionOn D (n:=Fintype.card (Site m))
    (p:=fun E => Stable A E R b) ?_ (Finset.card_le_univ _)
  intro D prev _
  have k (E) (e : D ⊂ E) : Stable A E R b := prev (Finset.card_le_univ E) e
  refine ⟨?_,fun S => deletion A D S b h k⟩
  by_cases e : ∀ z, z ∈ D
  · rw [vacant A b h.read D e,h.zero]
    exact one_ne_zero
  push Not at e
  obtain ⟨z,hz⟩ := e
  exact (missing A D z b h k hz).1

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.missing
#print axioms XuGap.RootedRatios.deletion
#print axioms XuGap.RootedRatios.stable
