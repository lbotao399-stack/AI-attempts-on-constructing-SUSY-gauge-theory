import SectorGap.InverseMoments

/-!
# From a bounded fourth moment to joint range

Approximate a possible defect vector by a domain vector first.
The degree of the inverse polynomial is chosen afterwards. Thus
a bound on the fourth moment suffices, without its convergence.
-/

noncomputable section
namespace SectorGap.Inverse
open Defect Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Submodule ℂ H} {D : Module.End ℂ E} {x v : E} {y : H}

theorem Fourth.kill (p : Fourth D x) (dense : Dense (E : Set H))
    (a : Denominator D) (car : Carries D x v)
    (zero : ∀ n : ℕ, ⟪y,((D^(n+1)) v : H)⟫_ℂ = 0) : ⟪y,(v : H)⟫_ℂ = 0 := by
  obtain ⟨W,Z,w,adj,rfl⟩ := car
  obtain ⟨C,hC,cost⟩ := p.bounds a
  let M := ‖Z (W x)‖ * C + 1
  have hM : 0 < M := by unfold M; positivity
  by_contra bad
  let r := ‖⟪y,(W x : H)⟫_ℂ‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr bad)
  obtain ⟨u,hu,close⟩ := dense.exists_dist_lt y (div_pos hr hM)
  rw [dist_eq_norm,lt_div_iff₀ hM] at close
  let z : E := ⟨u,hu⟩
  have zpos : 0 < ‖Z z‖ + 1 := by positivity
  obtain ⟨m,c,small,bound⟩ := cost _ (div_pos hr zpos)
  let R := error D m c
  have uniform : ‖(R (W x) : H)‖ ≤ M := by
    apply le_of_sq_le_sq _ hM.le
    have hh := (spectator (x := x) a w adj m c).trans
      (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
    apply hh.trans
    dsimp [M]
    nlinarith [mul_nonneg (norm_nonneg (Z (W x))) hC]
  have one : ‖⟪y-u,(R (W x) : H)⟫_ℂ‖ < r :=
    (norm_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left uniform (norm_nonneg _)).trans_lt close)
  have two : ‖⟪u,(R (W x) : H)⟫_ℂ‖ ≤ r := by
    change ‖⟪z,error D m c (W x)⟫_ℂ‖ ≤ _
    rw [← Module.End.mul_apply,(commutes w m c).eq,Module.End.mul_apply,adj]
    refine (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (‖Z z‖ + 1) * (r / (‖Z z‖ + 1)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) small (norm_nonneg _) zpos.le
      _ = r := mul_div_cancel₀ _ zpos.ne'
  have id : ⟪y,(R (W x) : H)⟫_ℂ = ⟪y,(W x : H)⟫_ℂ :=
    unchanged (D := D) (x := W x) ((innerSL ℂ y).comp E.subtypeL) zero m c
  have decomp : ⟪y,(W x : H)⟫_ℂ =
      ⟪y-u,(R (W x) : H)⟫_ℂ + ⟪u,(R (W x) : H)⟫_ℂ := by
    rw [inner_sub_left,sub_add_cancel,id]
  have lt : ‖⟪y,(W x : H)⟫_ℂ‖ < r+r :=
    (congrArg norm decomp).trans_lt ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le one two))
  exact (lt_irrefl _) (lt.trans_eq (add_halves _))

/-- The choice can be made separately for every field and test. -/
def EitherTest (D : Module.End ℂ E) (x : E) : Prop :=
  Sparse D x ∨ Fourth D x

theorem EitherTest.kill (p : EitherTest D x) (dense : Dense (E : Set H))
    (a : Denominator D) (car : Carries D x v)
    (zero : ∀ n : ℕ, ⟪y,((D^(n+1)) v : H)⟫_ℂ = 0) : ⟪y,(v : H)⟫_ℂ = 0 := by
  rcases p with g | q
  · obtain ⟨W,Z,w,adj,rfl⟩ := car
    exact cyclic_sparse (f := (innerSL ℂ y).comp E.subtypeL)
      a.symm a.pos (g.carry a w adj) zero
  exact q.kill dense a car zero

/-- Eliminate the two denominators successively. No common choice
of approximating polynomials or mixed bounds on them is involved. -/
theorem both {A B : Module.End ℂ E} (dense : Dense (E : Set H)) (a : Denominator A)
    (b : Denominator B) (ab : Commute A B) (ga : EitherTest A x) (gb : EitherTest B x)
    (ca : Carries A x v) (cb : Carries B x v)
    (zero : ∀ z, ⟪y,((A*B) z : H)⟫_ℂ = 0) : ⟪y,(v : H)⟫_ℂ = 0 := by
  apply gb.kill dense b cb
  intro n
  apply ga.kill dense a (ca.power b ab (n+1))
  intro m
  rw [← Module.End.mul_apply, pow_succ' A, pow_succ' B, ← mul_assoc,
    mul_assoc A, (ab.pow_left m).eq, ← mul_assoc, mul_assoc (A*B), Module.End.mul_apply]
  exact zero _

end SectorGap.Inverse

#print axioms SectorGap.Inverse.Fourth.kill
#print axioms SectorGap.Inverse.EitherTest.kill
#print axioms SectorGap.Inverse.both
