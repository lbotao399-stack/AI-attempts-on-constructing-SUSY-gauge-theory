import LatticeCentre.Geometry

/-! On a bounded set the weighted price in Board.exists_split is controlled
by finitely many unweighted derivatives of the same order. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

theorem weighted {f : Test} {R : ℝ} {r : ℕ} (s : tsupport f ⊆ Metric.closedBall 0 R)
    (u : small r f 1) :
    (Finset.Iic (8, r)).sup (schwartzSeminormFamily ℂ E4 ℂ) f ≤ (1 + |R|) ^ 8 := by
  refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k, j⟩ ij => ?_
  have a : k ≤ 8 := (Finset.mem_Iic.mp ij).1
  have b : j ≤ r := (Finset.mem_Iic.mp ij).2
  refine SchwartzMap.seminorm_le_bound ℂ k j f (by positivity) fun x => ?_
  by_cases hx : x ∈ tsupport f
  · have z : ‖x‖ ≤ R := by simpa using s hx
    have y : ‖x‖ ≤ 1 + |R| := by linarith [le_abs_self R]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ ‖x‖ ^ k * 1 :=
            mul_le_mul_of_nonneg_left (norm_bound u b x) (by positivity)
         _ ≤ (1 + |R|) ^ 8 := by
            rw [mul_one]
            exact (pow_le_pow_left₀ (norm_nonneg _) y k).trans
              (pow_le_pow_right₀ (by simp) a)
  · have z : x ∉ tsupport (iteratedFDeriv ℝ j f) :=
      fun w => hx (tsupport_iteratedFDeriv_subset j w)
    rw [off_support z, norm_zero, mul_zero]
    positivity

theorem extend_bound (r : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {F : Test →ₗ[ℂ] ℂ} {C : ℝ}, 0 ≤ C →
      ∀ {R : ℝ}, (∀ x : E4, ∀ g : Test, tsupport g ⊆ Metric.closedBall x 2 →
        tsupport g ⊆ Metric.closedBall 0 R → small r g 1 → ‖F g‖ ≤ C) →
      ∀ f : Test, tsupport f ⊆ Metric.closedBall 0 R → small r f 1 →
        ‖F f‖ ≤ W * (1 + |R|) ^ 8 * C := by
  obtain ⟨W, hw, split⟩ := Board.exists_split r
  refine ⟨W, hw, fun {F C} hc {R} near f s u => ?_⟩
  have h : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) s
  obtain ⟨J, x, g, b, e, hb, su, be⟩ := split f h 1 one_pos le_rfl
  have piece (j) : ‖F (g j)‖ ≤ b j * C := by
    refine scale_bound (K := Metric.closedBall (x j) 2 ∩ Metric.closedBall 0 R)
      (fun t ht => near (x j) t (fun _ h => (ht h).1) fun _ h => (ht h).2)
      ?_ (su j).1 (su j).2
    exact fun y hy => ⟨by simpa using cube zero_le_one ((hb j).2 y hy), s ((hb j).1 hy)⟩
  rw [e, map_sum]
  calc ‖∑ j ∈ J, F (g j)‖ ≤ ∑ j ∈ J, b j * C :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => piece j)
       _ ≤ W * (1 + |R|) ^ 8 * C := by
          rw [← Finset.sum_mul]
          simp only [one_pow, div_one] at be
          exact mul_le_mul_of_nonneg_right (be.trans (mul_le_mul_of_nonneg_left (weighted s u) hw)) hc

end LatticeCentre

#print axioms LatticeCentre.weighted
#print axioms LatticeCentre.extend_bound
