import TargetReconstruction.FluxInputs.LatticeBase

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

open Real (smoothTransition)
/-- The bump on the line. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

/-- The step difference is smooth. -/
theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

/-- The bump is supported on the unit interval about zero. -/
theorem bump_out {t : ℝ} (h : 1 < |t|) : bump t = 0 := by
  rcases lt_abs.1 h with h | h
  · simp [bump, Real.smoothTransition.one_of_one_le h.le, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1)]
  · simp [bump, Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0), Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0)]

/-- Summing the step differences leaves the two endpoints. -/
theorem tele (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bump (t - k) = Real.smoothTransition (t + n + 1) - Real.smoothTransition (t - n) := by
  induction n with
  | zero => simp [bump]
  | succ n ih =>
    have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih]
    · simp only [bump]; push_cast
      rw [show t - ((n : ℝ) + 1) + 1 = t - n by ring, show t - -((n : ℝ) + 1) + 1 = t + (n + 1) + 1 by ring,
        show t - -((n : ℝ) + 1) = t + n + 1 by ring]
      ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- The sum is one inside the interval. -/
theorem tele_one {n : ℕ} {t : ℝ} (h : |t| ≤ n) : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bump (t - k) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [tele, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The two halves of the bump have complementary integrals. -/
theorem bump_integral : ∫ x, bump x = 1 := by
  have h (a b : ℝ) := bump_smooth.continuous.intervalIntegrable a b (μ := volume)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1) 1)
      (fun x hx => bump_out (lt_of_not_ge fun e => hx (abs_le.mp e))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (h (-1) 0) (h 0 1)]
  have e := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := 1) bump 1
  simp only [zero_sub, sub_self] at e
  have cc : Continuous (fun x => bump (x - 1)) := bump_smooth.continuous.comp (continuous_id.sub continuous_const)
  rw [← e, ← intervalIntegral.integral_add (cc.intervalIntegrable _ _) (h _ _)]
  suffices (∫ x in (0:ℝ)..1, bump (x-1) + bump x) = ∫ _x in (0:ℝ)..1, (1:ℝ) by simpa using this
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  obtain ⟨h0,h1⟩ := hx
  simp [bump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1)]

def χ (y : X) := ∏ i, bump (y i)

/-- The spatial bump is smooth. -/
theorem smooth : ContDiff ℝ ∞ χ :=
  contDiff_prod fun i _ => bump_smooth.comp (contDiff_apply ℝ ℝ i)

/-- The spatial bump has compact support. -/
theorem compact : HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) 1)
  intro y hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => le_of_not_gt fun e => hy (Finset.prod_eq_zero (Finset.mem_univ i) (bump_out e))

def cut (n : ℕ) (y : X) := ∑ m ∈ box n, χ (y - pt m)

/-- The finite partition sums to one throughout the box. -/
theorem unity {n : ℕ} {y : X} (hy : ‖y‖ ≤ n) : cut n y = 1 := by
  have e := Finset.prod_univ_sum (ι := Fin 3) (κ := fun _ => ℤ)
    (fun _ => Finset.Icc (-(n : ℤ)) n) (fun i j => bump (y i - j))
  exact e.symm.trans (Finset.prod_eq_one fun i _ => tele_one ((norm_le_pi_norm y i).trans hy))

/-- The finite partition has compact support. -/
theorem cut_compact (n : ℕ) : HasCompactSupport (cut n) := by
  unfold cut
  induction box n using Finset.induction_on with
  | empty => simp; exact HasCompactSupport.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h : HasCompactSupport (fun y => χ (y - pt i)) := by
      simpa only [Homeomorph.coe_addRight, Function.comp_def, sub_eq_add_neg] using
        compact.comp_homeomorph (Homeomorph.addRight (-pt i))
    exact h.add ih

def tr (m : Z) (g : Test) := g.compSubConstCLM ℂ (inSpace (pt m))

/-- Evaluation commutes with a finite sum of tests. -/
theorem sum_eval (s : Finset Z) (f : Z → Test) (x : Space) :
    (∑ m ∈ s, f m) x = ∑ m ∈ s, f m x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih => rw [Finset.sum_insert hm, Finset.sum_insert hm, add_apply, ih]

variable {g : Test} {t : ℝ → ℝ}

/-- A translated cell has the same time profile. -/
theorem tr_eval (hg : ∀ x, g x = ↑(t (x 3) * χ (space x))) (m : Z) (x : Space) :
    tr m g x = ↑(t (x 3) * χ (space x - pt m)) := by
  simp [tr, SchwartzMap.compSubConstCLM_apply, hg]

/-- The summed cells give a profile with the finite partition as cutoff. -/
theorem sum_eval_tr (hg : ∀ x, g x = ↑(t (x 3) * χ (space x))) (n : ℕ) (x : Space) :
    (∑ m ∈ box n, tr m g) x = ↑(t (x 3) * cut n (space x)) := by
  simp only [sum_eval, tr_eval hg, cut, Finset.mul_sum, ofReal_sum]

/-- Fubini gives integral one for the spacetime cell. -/
theorem integral_cell (hg : ∀ x, g x = ↑(t (x 3) * χ (space x))) (it : ∫ x, t x = 1) :
    ∫ x, g x = 1 := by
  let p : Fin 4 → ℝ → ℝ := Fin.snoc (α := fun _ => ℝ → ℝ) (fun _ : Fin 3 => bump) t
  have e (x : Space) : g x = ↑(∏ i, p i (x i)) := by
    rw [hg, Fin.prod_univ_castSucc, mul_comm]
    simp only [p, Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  simp_rw [e]
  refine (integral_ofReal (μ := volume) (𝕜 := ℂ) (f := fun x : Space => ∏ i, p i (x i))).trans ?_
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).integral_comp'
    (g := fun y => ∏ i, p i (y i))
  change (∫ x : Space, ∏ i, p i (x i)) = _ at h
  rw [h, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_castSucc]
  simp only [p, Fin.snoc_castSucc, Fin.snoc_last, it, bump_integral, Finset.prod_const_one, one_mul]
  exact Complex.ofReal_one

end
end TargetReconstruction.Flux.Lattice

