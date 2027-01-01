import GeneratedSeries.Actual

/-! Connect any two projected sites by balls at the native radius, using signed periodic representatives. No short-step assumption on matrix entries. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}

theorem step (h : r ≤ nativeSupDist x y) :
    ∃ z, nativeSupDist x z ≤ r ∧ nativeSupDist z y ≤ nativeSupDist x y - r := by
  obtain ⟨d,e,b⟩ := nativeSupSpec x y
  let q : Index := fun i => max (-(r:ℤ)) (min (r:ℤ) (d i))
  refine ⟨torusShift x q,distance_le rfl ?_,distance_le (r:=d-q) ?_ ?_⟩
  · intro i
    simp only [q,abs_le]
    omega
  · rw [← split_shift,add_sub_cancel,e]
  intro i
  have u := abs_le.mp (b i)
  simp only [Pi.sub_apply,q,abs_le]
  omega

theorem single (hv : nativeSupDist x y ≤ r) : coverNumber r {x,y} ≤ 1 := by
  have e : region r {x} = actualSiteBall r x := by simp [region]
  have j : joins (region r {x}) := by rw [e]; exact ball_joins _ _
  refine (pay_cover j ?_).trans (by simp)
  rw [e]
  exact Finset.insert_subset (center _ _) (Finset.singleton_subset_iff.mpr (in_ball.mpr hv))

theorem bridge (hr : 0 < r) (x y : Site m) :
    coverNumber r {x,y} * r ≤ r + nativeSupDist x y := by
  induction n : nativeSupDist x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : nativeSupDist x y ≤ r
    · have h' := Nat.mul_le_mul_right r (single h)
      omega
    obtain ⟨z,a,b⟩ := step (le_of_not_ge h)
    have t := ih (nativeSupDist z y) (by omega) z rfl
    have v := cover_union (s:={x,z}) (t:={z,y}) r (by simp : z ∈ ({x,z} : Finset _)) (by simp)
    have u := v.trans (Nat.add_le_add_right (single a) _)
    have sub : ({x,y} : Finset _) ⊆ {x,z} ∪ {z,y} := by intro i e; simp at e ⊢; tauto
    have w := Nat.mul_le_mul_right r ((cover_mono sub).trans u)
    rw [Nat.add_mul,one_mul] at w
    omega

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.step
#print axioms XuGap.RatioSupport.single
#print axioms XuGap.RatioSupport.bridge
