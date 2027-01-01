import ReadingFit.Complete

/-! In the complete spinor model the entire fitted vector equals the bare moments, even though the individual projected readings mix them. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {b : Bool} {d : ℕ}

theorem span_exact (x : Inputs DataAt b d) (i : Menu b d) (l : BasisAt (level i)) :
    spanMap flatColumn b d x (profile i) l.val = x i l := by
  simp only [spanMap,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Finset.sum_apply,insert,shift_at]
  rw [Finset.sum_eq_single i]
  · rw [if_pos le_rfl,tsub_self,flat_at,dif_pos l.property,if_pos rfl]
  · intro j _ ne
    split
    next e =>
      rw [flat_at]
      by_cases u : weight l.val = level j
      · have k : profile i - profile j ≠ 0 := by
          intro z
          exact ne (same_entry (u.symm.trans l.property)
            (le_antisymm e (tsub_eq_zero_iff_le.mp z)))
        rw [dif_pos u,if_neg k]
      · exact dif_neg u
    next => rfl
  · simp

theorem fit_exact {P : Symbol} (h : AtOrigin P) (x : Responses ArrayRow)
    (i : Menu b d) (l : BasisAt (level i)) :
    fit (flat P h).read flatColumn b d x i l = x (profile i) l.val := by
  let T := flat P h
  have e : retain b d (T.orders ()) (profile i) l.val := by
    rw [← accept_iff,l.property]
    simpa only [T,flat,curvature,List.map_nil,List.sum_nil,zero_add] using i.property
  have z := (T.bare_iff _).mp ((flat_ok h b d).1.zero x) () (profile i) l.val e
  change x (profile i) l.val - spanMap flatColumn b d (fit T.read flatColumn b d x)
    (profile i) l.val = 0 at z
  rw [span_exact] at z
  exact (sub_eq_zero.mp z).symm

theorem true_fit (K : Kernel) (M : ℕ) [NeZero M] (x : Responses ArrayRow)
    (i : Menu b d) (l : BasisAt (level i)) :
    fit (readFlat (table K M)) flatColumn b d x i l = x (profile i) l.val :=
  fit_exact (physical_origin K M) x i l

end ReadingFit

#print axioms ReadingFit.span_exact
#print axioms ReadingFit.fit_exact
#print axioms ReadingFit.true_fit
