import Recon.Stmt.Tube

/-! # Translations of all points

`shiftFamily : ShiftFamily`. The bounds `semi_tr` and `semi_cont` are those of `GoT.Point`, for functions on a normed space. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter GoT

namespace Recon.Shift

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Translation of a Schwartz function. For `V = Fin m → E4` this is `tr`. -/
abbrev sh (a : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := SchwartzMap.compSubConstCLM ℂ a

theorem iter_tr (n : ℕ) (f : 𝓢(V, ℂ)) (y x : V) :
    iteratedFDeriv ℝ n (sh y f) x = iteratedFDeriv ℝ n f (x - y) :=
  congrFun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := f) n y) x

theorem semi_tr (k n : ℕ) (g : 𝓢(V, ℂ)) : ∃ C, 0 ≤ C ∧ ∀ y,
    SchwartzMap.seminorm ℂ k n (sh y g) ≤ C * (1 + ‖y‖) ^ k := by
  refine ⟨2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g + SchwartzMap.seminorm ℂ 0 n g),
    by positivity, fun y => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  rw [iter_tr]
  have a : ‖x‖ ^ k ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖y‖ ^ k) := by
    refine le_trans ?_ (add_pow_le (norm_nonneg _) (norm_nonneg _) k)
    gcongr
    simpa using norm_add_le (x - y) y
  have b := SchwartzMap.le_seminorm ℂ k n g (x - y)
  have c := SchwartzMap.le_seminorm ℂ 0 n g (x - y)
  rw [pow_zero, one_mul] at c
  have e1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg y])
  have e2 : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := by gcongr; linarith
  calc _ ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖y‖ ^ k) * ‖iteratedFDeriv ℝ n g (x - y)‖ := by gcongr
    _ = 2 ^ (k - 1) * (‖x - y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖ +
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖) := by ring
    _ ≤ 2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g * (1 + ‖y‖) ^ k +
        (1 + ‖y‖) ^ k * SchwartzMap.seminorm ℂ 0 n g) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact b.trans (le_mul_of_one_le_right (by positivity) e1)
      · exact mul_le_mul e2 c (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `norm_smul`, which `rw` does not find for multilinear maps. -/
theorem norm_smul_multi {n : ℕ} (r : ℝ) (u : V [×n]→L[ℝ] ℂ) : ‖r • u‖ = ‖r‖ * ‖u‖ := norm_smul r u

theorem semi_cont (k n : ℕ) (g : 𝓢(V, ℂ)) : ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (sh y g - g) ≤ C * ‖y‖ := by
  obtain ⟨C, C0, hC⟩ := semi_tr k (n + 1) g
  refine ⟨C * 2 ^ k, by positivity, fun y hy => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have e : iteratedFDeriv ℝ n (sh y g - g : 𝓢(V, ℂ)) x =
      iteratedFDeriv ℝ n g (x - y) - iteratedFDeriv ℝ n g x := by
    rw [← iter_tr]
    exact iteratedFDeriv_sub_apply ((sh y g).smooth n).contDiffAt (g.smooth n).contDiffAt
  have df (z : V) : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) z :=
    (g.smooth (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) z
  have b (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ ≤ C * 2 ^ k := by
    rw [← iter_tr]
    refine (SchwartzMap.le_seminorm ℂ k (n + 1) _ x).trans ((hC _).trans ?_)
    have : ‖t • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (norm_nonneg _) hy
    gcongr
    linarith
  have m := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => (‖x‖ ^ k) • iteratedFDeriv ℝ n g (x - t • y))
    (f' := fun t : ℝ => (‖x‖ ^ k) • fderiv ℝ (iteratedFDeriv ℝ n g) (x - t • y) (-y))
    (C := C * 2 ^ k * ‖y‖)
    (fun t _ => by
      have a : HasDerivAt (fun r : ℝ => x - r • y) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_sub x
      exact (((df _).hasFDerivAt.comp_hasDerivAt t a).const_smul (‖x‖ ^ k)).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_smul_multi, norm_pow, norm_norm]
      calc _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ * ‖y‖) := by
            gcongr
            rw [← norm_fderiv_iteratedFDeriv, ← norm_neg y]
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ * ‖y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (b t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
  simp only [one_smul, zero_smul, sub_zero] at m
  rw [← smul_sub, norm_smul_multi, norm_pow, norm_norm] at m
  rw [e]
  exact m

theorem tr_tr (a b : Fin m → E4) (g : 𝓢(Fin m → E4, ℂ)) : tr a (tr b g) = tr (a + b) g := by
  ext x; simp only [SchwartzMap.compSubConstCLM_apply]; congr 1; abel

theorem continuous_tr (g : 𝓢(Fin m → E4, ℂ)) : Continuous fun x => tr x g := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine ((schwartz_withSeminorms ℂ (Fin m → E4) ℂ).tendsto_nhds _ _).mpr fun ⟨k, n⟩ ε hε => ?_
  obtain ⟨D, -, hD⟩ := semi_cont k n (tr x g)
  have t : Tendsto (fun y => D * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y => D * ‖y - x‖ := by fun_prop
    simpa using this.tendsto x
  filter_upwards [Metric.closedBall_mem_nhds x one_pos, t.eventually_lt_const hε] with y hy h
  have hy : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
  have e : tr y g - tr x g = tr (y - x) (tr x g) - tr x g := by rw [tr_tr, sub_add_cancel]
  rw [e]
  exact (hD _ hy).trans_lt h

theorem integrable_tr (h g : 𝓢(Fin m → E4, ℂ)) (k n : ℕ) :
    Integrable fun x => SchwartzMap.seminorm ℂ k n (h x • tr x g) := by
  haveI : (volume : Measure (Fin m → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨D, D0, hD⟩ := semi_tr k n g
  have i : Integrable fun x : Fin m → E4 => D * (2 ^ k * (‖h x‖ + ‖x‖ ^ k * ‖h x‖)) :=
    ((h.integrable.norm.add (h.integrable_pow_mul volume k)).const_mul _).const_mul _
  have c : Continuous fun x => SchwartzMap.seminorm ℂ k n (h x • tr x g) :=
    ((schwartz_withSeminorms ℂ (Fin m → E4) ℂ).continuous_seminorm (k, n)).comp (h.continuous.smul (continuous_tr g))
  refine i.mono' c.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (apply_nonneg _ _), map_smul_eq_mul]
  have p : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    refine (add_pow_le zero_le_one (norm_nonneg x) k).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · exact Nat.sub_le _ _
  calc _ ≤ ‖h x‖ * (D * (2 ^ k * (1 + ‖x‖ ^ k))) := by
        gcongr
        exact (hD x).trans (by gcongr)
    _ = _ := by ring

end Recon.Shift

namespace Recon

theorem shiftFamily : ShiftFamily := fun _ P Q => ⟨Shift.continuous_tr Q, Shift.integrable_tr P Q⟩

example : ShiftFamily := shiftFamily

end Recon
