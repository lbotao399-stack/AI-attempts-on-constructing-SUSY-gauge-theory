import Paper.UnusedLinks

/-! # The cost of translating a fine link in the smooth Wilson weight -/

namespace Paper.Occupied
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Uniform continuity at the identity is used only at one plaquette. -/
theorem cutoff_ratio {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ g h : SU2, size g ≤ r → size h ≤ r → c g / 2 ≤ c h := by
  obtain ⟨f,hf,e⟩ := hc.smooth
  have j : f 2 = c 1 := by rw [e]; simp
  have v : 0 < f 2 := j.symm ▸ hc.one
  have a : ∀ᶠ y in 𝓝 (2:ℝ), (2:ℝ)/3 * f 2 < f y ∧ f y < (4:ℝ)/3 * f 2 :=
    hf.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨b,hb,w⟩ := Metric.eventually_nhds_iff.mp a
  have local_bound (u : SU2) (hu : size u ≤ Real.sqrt (b/2)) :
      (2:ℝ)/3 * f 2 < c u ∧ c u < (4:ℝ)/3 * f 2 := by
    rw [e]
    apply w
    rw [Real.dist_eq,abs_sub_comm,← size_trace]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_lt
      ((Real.sq_sqrt (half_pos hb).le).trans_lt (half_lt_self hb))
  refine ⟨Real.sqrt (b/2),Real.sqrt_pos.mpr (half_pos hb),fun g h hg hh => ?_⟩
  linarith only [(local_bound g hg).2,(local_bound h hh).1]

/-- The loss from a changed face. -/
theorem moved_face {c : SU2 → ℝ} (hc : IsCutoff c)
    {β t : ℝ} (p : 0 ≤ β) (u : 0 < t)
    (f : ∀ g h : SU2, size g ≤ 4*t → size h ≤ 4*t → c g / 2 ≤ c h)
    {g h : SU2} (a : size g ≤ t) (b : size h ≤ 4*t) :
    (Real.exp (-(8*β*t^2))/2) * (Real.exp (β/2 * (trace g.val).re) * c g) ≤
      Real.exp (β/2 * (trace h.val).re) * c h := by
  rw [show Real.exp (-(8*β*t^2))/2 * (Real.exp (β/2 * (trace g.val).re) * c g) =
        Real.exp (-(8*β*t^2)) * Real.exp (β/2 * (trace g.val).re) * (c g/2) by ring,
      ← Real.exp_add]
  apply mul_le_mul _ (f _ _ (by linarith) b) (half_pos (show 0 < c g from ?_)).le (Real.exp_pos _).le
  · rw [Real.exp_le_exp,Wilson.trace_loss,Wilson.trace_loss]
    have w : size h^2 ≤ (4*t)^2 := pow_le_pow_left₀ (norm_nonneg _) b 2
    nlinarith only [mul_le_mul_of_nonneg_left w p,mul_nonneg p (sq_nonneg (size g))]
  have k := f 1 g (by simp [size,u.le]) (by linarith)
  exact lt_of_lt_of_le (half_pos hc.one) k

/-- The two starts of positive faces through the moved edge, for each
of the three transverse directions. -/
def faceCost (q : ℝ) (z : Lattice N) (p : Lattice N × Fin 4 × Fin 4) : ℝ :=
  if p.2.1=0 ∧ 0<p.2.2 then
    (if p.1=z then q else 1) * (if p.1=z-unitStep p.2.2 then q else 1)
  else 1

theorem faceCost_nonneg {q : ℝ} (p : 0 ≤ q) (z : Lattice N) (i) :
    0 ≤ faceCost q z i := by
  unfold faceCost
  split_ifs <;> positivity

theorem six_faces (q : ℝ) (z : Lattice N) :
    (∏ p, faceCost q z p) = q^6 := by
  rw [Fintype.prod_prod_type,Finset.prod_comm,Fintype.prod_prod_type]
  have f (i j : Fin 4) :
      (∏ y : Lattice N, faceCost q z (y,i,j)) =
        if i=0 ∧ 0<j then q*q else 1 := by
    by_cases h : i=0 ∧ 0<j
    · simp only [faceCost,if_pos h,Finset.prod_mul_distrib,Fintype.prod_ite_eq']
    simp only [faceCost,if_neg h,Finset.prod_const_one]
  simp_rw [f]
  simp [Fin.prod_univ_four]
  ring

theorem move_weight {c : SU2 → ℝ} (hc : IsCutoff c)
    {β t s : ℝ} (p : 0 ≤ β) (u : 0 < t)
    (f : ∀ g h : SU2, size g ≤ 4*t → size h ≤ 4*t → c g / 2 ≤ c h)
    (v : size (arc 0 s) = 3*t) (x : Lattice N)
    {U : GaugeField (N*2)} (w : U ∈ smallAt t x) :
    (Real.exp (-(8*β*t^2))/2)^6 * wilsonWeight β c U ≤
      wilsonWeight β c (move x s U) := by
  have m := move_radius v x w
  rw [← six_faces _ (unusedSite x),wilsonWeight,wilsonWeight,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro a _
    apply mul_nonneg (faceCost_nonneg (by positivity) _ _)
    split
    · exact mul_nonneg (Real.exp_pos _).le (hc.nonneg _)
    exact one_pos.le
  rintro ⟨y,i,j⟩ _
  simp only [faceCost]
  by_cases d : i < j
  · rw [if_pos d,if_pos d]
    by_cases z : i = 0
    · subst i
      rw [if_pos ⟨rfl,d⟩]
      by_cases a : y = unusedSite x
      · subst y
        rw [if_pos rfl,if_neg (show unusedSite x ≠ unusedSite x - unitStep j from
          fun r => unused_step x x j (eq_sub_iff_add_eq.mp r)),mul_one]
        exact moved_face hc p u f (w j d).1 (m j d).1
      rw [if_neg a,one_mul]
      by_cases e : y = unusedSite x - unitStep j
      · rw [if_pos e,e]
        exact moved_face hc p u f (w j d).2 (m j d).2
      rw [if_neg e,one_mul,move_untouched _ _ _ d (fun _ => a)
        (fun _ h => e (eq_sub_iff_add_eq.mpr h))]
    rw [if_neg (fun m => z m.1),one_mul,
      move_untouched _ _ _ d (fun r => (z r).elim) (fun r => (z r).elim)]
  have z : ¬(i=0 ∧ 0<j) := by rintro ⟨rfl,h⟩; exact d h
  rw [if_neg z,if_neg d,if_neg d,one_mul]

end
end Paper.Occupied
