import OccupiedCover.Steps

/-! The donor ball is connected by axis steps. No diagonal edge is needed, even for a ball that overlaps its own period lifts. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

theorem ball_out (P : Site n → Prop) (h : ∀ u ∈ actualSiteBall b x, ∀ v ∈ actualSiteBall b x,
    neighbor u v → P u → P v) (hx : P x) (hy : y ∈ actualSiteBall b x) : P y := by
  obtain ⟨r,er,hr⟩ := nativeSupSpec x y
  have bound (i : Fin 4) : |r i| ≤ (b:ℤ) := (hr i).trans (Int.ofNat_le.mpr (in_ball.mp hy))
  let part := fun (s : Finset (Fin 4)) (i : Fin 4) => if i ∈ s then r i else 0
  have go (s : Finset (Fin 4)) : P (torusShift x (part s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have id : torusShift x (part ∅) = x := by ext i; simp [torusShift,part]
      exact id.symm ▸ hx
    | @insert i s hi ih =>
      have id : part (insert i s) = part s + offset i (r i) := by
        ext j
        by_cases e : j = i <;> simp [part,offset,e,hi]
      rw [id]
      refine reach_offset i (part s) (by simp [part,hi]) ?_ ?_ ih _ (bound i)
      · intro j
        by_cases e : j ∈ s
        · simpa [part,e] using bound j
        · simp [part,e]
      exact fun v w hv hw => h _ (shiftInBall b x v hv) _ (shiftInBall b x w hw)
  have full : part Finset.univ = r := by ext; simp [part]
  rw [← er, ← full]
  exact go _

theorem ball_joins (b : ℕ) (x : Site n) : joins (actualSiteBall b x) := by
  intro P e y hy z hz u
  apply ball_out P e _ hz
  by_contra g
  apply ball_out (fun v => ¬ P v) _ g hy u
  exact fun v hv w hw a q t => q (e w hw v hv a.symm t)

theorem center (b : ℕ) (x : Site n) : x ∈ actualSiteBall b x :=
  in_ball.mpr ((distance_self x).trans_le (Nat.zero_le _))

theorem joins.level {s : Finset (Site n)} (hs : joins s) (hx : x ∈ s) (hy : y ∈ s)
    (h : a ≤ nativeSupDist x y) : ∃ z ∈ s, nativeSupDist x z = a := by
  by_cases g : a = 0
  · exact ⟨x,hx,(distance_self _).trans g.symm⟩
  by_contra! hn
  apply (not_lt.mpr h)
  refine hs (fun z => nativeSupDist x z < a) ?_ x hx y hy ?_
  · intro v _ w hw e k
    have d := (distance_add x v w).trans (Nat.add_le_add_left e.1 _)
    exact lt_of_le_of_ne (by omega) (hn w hw)
  · rw [distance_self]
    omega

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.ball_out
#print axioms XuGap.OccupiedCover.ball_joins
#print axioms XuGap.OccupiedCover.center
#print axioms XuGap.OccupiedCover.joins.level
