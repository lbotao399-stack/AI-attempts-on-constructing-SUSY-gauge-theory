import TargetReconstruction.Turn.Nodes

/-! # The smeared turn defect as a sum over sites -/

namespace TargetReconstruction
open Paper
noncomputable section

variable {i j : Fin 4} {N : ℕ+}

/-- The same signed permutation acts on sites and on period indices. -/
private def turnEquiv {α : Type} [AddCommGroup α] (ne : i ≠ j) : Equiv.Perm (Fin 4 → α) where
  toFun x k := if k = j then x i else if k = i then -x j else x k
  invFun x k := if k = i then x j else if k = j then -x i else x k
  left_inv x := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [ne.symm]
  right_inv x := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [ne.symm]

private lemma turnEven (ne : i ≠ j) (m : Fin 4 → ℤ) :
    Even (∑ k, turnEquiv ne m k) ↔ Even (∑ k, m k) := by
  have h (k) : turnEquiv ne m k = m (Equiv.swap i j k) - (if k = i then 2 * m j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [turnEquiv, ne, two_mul]
    by_cases hj : k = j
    · subst k
      simp [turnEquiv, hi]
    simp [turnEquiv, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (Equiv.swap i j) m]
  simp [Int.even_sub]

private lemma wrapTurn (ne : i ≠ j) (d : ℝ) (b : Bool) (y : Space) (f f' : Test)
    (h : ∀ z, f' (quarterPoint i j z) = f z) :
    wrapped d b f' (quarterPoint i j y) = wrapped d b f y := by
  unfold wrapped
  rw [← (turnEquiv (α := ℤ) ne).tsum_eq]
  apply tsum_congr
  intro m
  have he : quarterPoint i j y + d • (WithLp.toLp 2 fun k => (turnEquiv (α := ℤ) ne m k : ℝ) : Space) =
      quarterPoint i j (y + d • (WithLp.toLp 2 fun k => (m k : ℝ) : Space)) := by
    ext k
    by_cases hj : k = j <;> by_cases hi : k = i <;> simp [quarterPoint, turnEquiv, hj, hi, ne, add_comm]
  simp only [he, h, turnEven ne]

private lemma wrapPeriod (d : ℝ) (b : Bool) (y : Space) (i : Fin 4) (f : Test) :
    wrapped d b f (y + d • EuclideanSpace.single i 1) = wrapped d (!b) f y := by
  let e := Equiv.addRight (Pi.single i (1 : ℤ) : Fin 4 → ℤ)
  symm
  unfold wrapped
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  have he : (WithLp.toLp 2 fun k => (e m k : ℝ) : Space) =
      EuclideanSpace.single i 1 + (WithLp.toLp 2 fun k => (m k : ℝ) : Space) := by
    ext k
    by_cases hk : k = i <;> simp [e, hk, add_comm]
  have hs : ∑ k, e m k = (∑ k, m k) + 1 := by
    simp [e, Finset.sum_add_distrib, Pi.single_apply]
  rw [he, hs, smul_add, ← add_assoc]
  cases b <;> simp

private lemma turnVal {n : ℕ} [NeZero n] (u : ZMod n) :
    (-u).valMinAbs = -u.valMinAbs + (if Even n ∧ u = ((n / 2 : ℕ) : ZMod n) then (n : ℤ) else 0) := by
  have hn := NeZero.pos n
  have hr := u.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at hr
  have he : u = ((n / 2 : ℕ) : ZMod n) ↔ u.valMinAbs = ((n / 2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_spec, Int.cast_natCast, Set.mem_Ioc]
    exact (and_iff_left (by omega)).symm
  rw [ZMod.valMinAbs_spec, Set.mem_Ioc]
  simp only [he, Nat.even_iff]
  split_ifs <;> refine ⟨by simp, by omega⟩

open Classical in
private lemma turnPosition (ne : i ≠ j) (d : ℝ) (x : Lattice N) :
    position (d / N) (quarterSite i j x) = quarterPoint i j (position (d / N) x) +
      (if AtQuarterSeam j x then d • EuclideanSpace.single i 1 else 0) := by
  ext k
  by_cases hi : k = i
  · subst k
    have hn : (N : ℝ) ≠ 0 := by positivity
    simp only [position, quarterSite, quarterPoint, PiLp.toLp_apply, PiLp.add_apply, if_neg ne, if_true,
      turnVal, AtQuarterSeam, AtSeam]
    split_ifs <;> simp
    field_simp
  · by_cases hj : k = j <;> split <;> simp [position, quarterSite, quarterPoint, hi, hj, ne.symm]

open Classical in
private lemma wrapSite (ne : i ≠ j) (d : ℝ) (b : Bool) (x : Lattice N) (f f' : Test)
    (h : ∀ z, f' (quarterPoint i j z) = f z) :
    wrapped d b f' (position (d / N) (quarterSite i j x)) =
      wrapped d (if AtQuarterSeam j x then !b else b) f (position (d / N) x) := by
  rw [turnPosition ne]
  split
  · rw [wrapPeriod, wrapTurn ne d _ _ f f' h]
  · rw [add_zero, wrapTurn ne d _ _ f f' h]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private lemma parTwice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  change (o.rot (-1,-1) * o.rot (-1,-1)) v = v
  rw [← map_mul, show ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 by ext <;> simp, map_one]
  rfl

private lemma parRot (o : Ops V) (g : SL2 × SL2) (v : V) :
    o.par (o.rot g v) = o.rot g (o.par v) := by
  change (o.rot (-1,-1) * o.rot g) v = (o.rot g * o.rot (-1,-1)) v
  rw [← map_mul, ← map_mul, show ((-1,-1) : SL2 × SL2) * g = g * (-1,-1) by apply Prod.ext <;> simp]

theorem defectAtSites_of (hp : QuarterPoints) : DefectAtSites := by
  classical
  intro V _ _ o N F d _ i j ne A B q v f f' hf U
  have h (z : Space) : f' (quarterPoint i j z) = f z := hf z _ (hp i j ne A B q z)
  have hs (x : Lattice N) : turnEquiv ne x = quarterSite i j x := rfl
  rw [SiteFields.turnDefect, SiteFields.smeared, SiteFields.smeared, map_sum,
    ← Equiv.sum_comp (turnEquiv (α := ZMod N.val) ne), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hs, map_smul, ← smul_sub]
  simp only [SiteFields.siteDefect, wrapSite ne d _ x f f' h, map_add, map_smul, parRot, smul_sub, sub_add_sub_comm]
  by_cases hx : AtQuarterSeam j x
  · simp only [if_pos hx, Bool.not_true, Bool.not_false, parTwice]
    rw [add_comm]
  · simp only [if_neg hx]

end
end TargetReconstruction
