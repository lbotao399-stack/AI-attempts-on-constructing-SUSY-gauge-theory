import LatticeDag.XiSymmetry

/-! # A function that is holomorphic in the tube and vanishes at the ordered Euclidean points is zero -/

noncomputable section

open scoped Topology
open MeasureTheory Filter Complex GoT LatticeGap Set

namespace LatticeDag.Action

variable {k : ℕ}

theorem tube_of_euclid {D : (Fin k → Fin 4 → ℂ) → ℂ} (hD : DifferentiableOn ℂ D (tube k))
    (h : ∀ x : Fin k → E4, (∀ i j, i < j → x i 0 < x j 0) → D (euclid x) = 0) : EqOn D 0 (tube k) := by
  intro z hz
  -- `z` lies on a complex line with Euclidean points at the real parameters
  let u (t : ℝ) : Fin k → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    if μ = 0 then (z j 0).im - t * (z j 0).re else (z j μ).re + t * (z j μ).im
  let l (w : ℂ) : Fin k → Fin 4 → ℂ := fun j μ =>
    if μ = 0 then ((z j 0).im - w * (z j 0).re) * I else (z j μ).re + w * (z j μ).im
  have lI : l I = z := by
    funext j μ
    by_cases hμ : μ = 0
    · subst hμ; apply Complex.ext <;> simp [l]
    · apply Complex.ext <;> simp [l, hμ]
  have lr (t : ℝ) : l t = euclid (u t) := by
    funext j μ
    by_cases hμ : μ = 0
    · subst hμ; simp [l, u, euclid]
    · simp [l, u, euclid, hμ]
  have ld : Differentiable ℂ l := by
    refine differentiable_pi.2 fun j => differentiable_pi.2 fun μ => ?_
    by_cases hμ : μ = 0 <;> simp only [l, hμ, if_true, if_false] <;> fun_prop
  set U : Set ℂ := l ⁻¹' tube k
  have Uo : IsOpen U := tube_open.preimage ld.continuous
  have Uc : Convex ℝ U := by
    intro p hp q hq a b ha hb hab
    have e : l (a • p + b • q) = a • l p + b • l q := by
      have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
      funext j μ
      by_cases hμ : μ = 0
      · simp only [l, hμ, if_true, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        linear_combination (-((z j 0).im : ℂ) * I) * hab'
      · simp only [l, hμ, if_false, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        linear_combination (-((z j μ).re : ℂ)) * hab'
    change l _ ∈ tube k
    rw [e]
    exact tube_convex hp hq ha hb hab
  have ord0 : ∀ i j : Fin k, i < j → (z i 0).im < (z j 0).im := by
    intro i j hij
    have key : ∀ (n : ℕ) (i j : Fin k), i.val + (n + 1) = j.val → (z i 0).im < (z j 0).im := by
      intro n
      induction n with
      | zero => intro i j e; have := (hz i j (by omega)).1; rw [Complex.sub_im] at this; linarith
      | succ n ih =>
        intro i j e
        have a := ih i ⟨i.val + (n + 1), by omega⟩ rfl
        have b := (hz ⟨i.val + (n + 1), by omega⟩ j (by simp; omega)).1
        rw [Complex.sub_im] at b; linarith
    exact key (j.val - i.val - 1) i j (by have := Fin.lt_def.1 hij; omega)
  have m0 : (0 : ℂ) ∈ U := by
    have e := lr 0
    rw [Complex.ofReal_zero] at e
    change l 0 ∈ tube k
    rw [e]
    exact euclid_mem fun i j hij => by simpa [u] using ord0 i j hij
  have mI : I ∈ U := by change l I ∈ tube k; rw [lI]; exact hz
  have an : DifferentiableOn ℂ (D ∘ l) U := hD.comp ld.differentiableOn fun w hw => hw
  have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact k.ne' (Complex.ofReal_eq_zero.mp h)
  have ev : ∀ᶠ n : ℕ in atTop, D (l ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) = 0 := by
    have t0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have o : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j : Fin k, i < j → u s i 0 < u s j 0 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i < j
      · have c : ContinuousAt (fun s : ℝ => u s j 0 - u s i 0) 0 := by
          simp only [u, WithLp.equiv_symm_pi_apply, if_true]; fun_prop
        have := c.eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa [u] using ord0 i j hij))
        filter_upwards [this] with s hs _ using by linarith
      · exact Eventually.of_forall fun _ h => absurd h hij
    filter_upwards [t0.eventually o] with n hn
    rw [lr]; exact h _ hn
  have := (an.analyticOnNhd Uo).eqOn_zero_of_preconnected_of_frequently_eq_zero Uc.isPreconnected m0 (t.frequently ev.frequently) mI
  simpa [lI] using this

end LatticeDag.Action
