import LatticeGap.Limit
import GoT.Lib.Shrink
import LatticeGap.Checks.Radial

/-! There is at most one function in the tube with given boundary values. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open MeasureTheory Filter Complex Set GoT

namespace LatticeGap

variable {k : ℕ}

/-- The real point `x`, moved by `w · j` in the time of the point number `j`. -/
def pt (x : Fin k → E4) (w : ℂ) : Fin k → Fin 4 → ℂ :=
  fun j μ => (x j μ : ℂ) + if μ = 0 then w * (j.val : ℂ) else 0

theorem pt_cont : Continuous fun p : (Fin k → E4) × ℂ => pt p.1 p.2 := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  have a : Continuous fun p : (Fin k → E4) × ℂ => ((p.1 j μ : ℝ) : ℂ) := by fun_prop
  by_cases h : μ = 0
  · simp only [pt, h, if_true] at a ⊢; fun_prop
  · simp only [pt, h, if_false]; fun_prop

theorem pt_diff (x : Fin k → E4) : Differentiable ℂ (pt x) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  by_cases h : μ = 0
  · simp only [pt, h, if_true]; fun_prop
  · simp only [pt, h, if_false]; fun_prop

theorem pt_mem (x : Fin k → E4) {w : ℂ} (hw : w ∈ upper) : pt x w ∈ tube k := by
  intro i j h
  have hw : 0 < w.im := hw
  have e : (j.val : ℝ) = i.val + 1 := by exact_mod_cast h.symm
  have a : (pt x w j 0 - pt x w i 0).im = w.im := by simp [pt, e]; ring
  have b (s : Fin 3) : (pt x w j s.succ - pt x w i s.succ).im = 0 := by simp [pt, Fin.succ_ne_zero]
  rw [a]
  refine ⟨hw, ?_⟩
  simp only [b]
  simpa using pow_pos hw 2

/-- The condition on imaginary parts is open and convex along a line. -/
theorem tube_open : IsOpen (tube k) := by
  have : tube k = ⋂ i : Fin k, ⋂ j : Fin k, ⋂ _ : i.val + 1 = j.val,
      {z | 0 < (z j 0 - z i 0).im ∧
        ∑ s : Fin 3, (z j s.succ - z i s.succ).im ^ 2 < (z j 0 - z i 0).im ^ 2} := by
    ext; simp [tube]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  rw [setOf_and]
  refine (isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_) <;> fun_prop

theorem cone_convex : Convex ℝ {p : ℝ × (Fin 3 → ℝ) | 0 < p.1 ∧ ∑ s, p.2 s ^ 2 < p.1 ^ 2} := by
  have e : {p : ℝ × (Fin 3 → ℝ) | 0 < p.1 ∧ ∑ s, p.2 s ^ 2 < p.1 ^ 2} =
      {p | ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm p.2‖ < p.1} := by
    ext p
    simp only [mem_setOf_eq, EuclideanSpace.norm_eq, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
    constructor
    · rintro ⟨a, b⟩; exact (Real.sqrt_lt' a).mpr b
    · intro h
      have : 0 < p.1 := (Real.sqrt_nonneg _).trans_lt h
      exact ⟨this, (Real.sqrt_lt' this).mp h⟩
  rw [e]
  intro p hp q hq a b ha hb hab
  simp only [mem_setOf_eq] at *
  calc _ ≤ a * ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm p.2‖ + b * ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm q.2‖ := by
        have := norm_add_le (a • (WithLp.equiv 2 (Fin 3 → ℝ)).symm p.2)
          (b • (WithLp.equiv 2 (Fin 3 → ℝ)).symm q.2)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
        exact this
    _ < _ := by
        change _ < a * p.1 + b * q.1
        rcases ha.eq_or_lt with h | h
        · subst h
          have : b = 1 := by linarith
          subst this; simpa using hq
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h) (mul_le_mul_of_nonneg_left hq.le hb)

theorem tube_convex : Convex ℝ (tube k) := by
  intro z hz z' hz' a b ha hb hab i j h
  have := @cone_convex ((z j 0 - z i 0).im, fun s => (z j s.succ - z i s.succ).im) (hz i j h)
    ((z' j 0 - z' i 0).im, fun s => (z' j s.succ - z' i s.succ).im) (hz' i j h) a b ha hb hab
  simp only [mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  have e (μ) : ((a • z + b • z') j μ - (a • z + b • z') i μ).im =
      a * (z j μ - z i μ).im + b * (z' j μ - z' i μ).im := by
    simp; ring
  simp only [e]
  exact this

/-- A holomorphic function in the tube with boundary value zero is zero. -/
theorem tube_unique {D : (Fin k → Fin 4 → ℂ) → ℂ} (hD : DifferentiableOn ℂ D (tube k))
    (h0 : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, D (pt x (ε * I)) * ∏ j, h j (x j)) (𝓝[>] 0) (𝓝 0)) :
    EqOn D 0 (tube k) := by
  -- the products of test functions
  have Hc (h : Fin k → Test) : Continuous fun x : Fin k → E4 => ∏ j, h j (x j) :=
    continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)
  have Hs (h : Fin k → Test) (hh : ∀ j, HasCompactSupport (h j)) :
      HasCompactSupport fun x : Fin k → E4 => ∏ j, h j (x j) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => (hh j).isCompact)
      fun x hx j _ => subset_tsupport _ fun h' => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ j) h'
  have Kc : ContinuousOn (fun p : (Fin k → E4) × ℂ => D (pt p.1 p.2)) (univ ×ˢ upper) :=
    hD.continuousOn.comp pt_cont.continuousOn fun p hp => pt_mem p.1 hp.2
  have Kd (x : Fin k → E4) : DifferentiableOn ℂ (fun w => D (pt x w)) upper :=
    hD.comp (pt_diff x).differentiableOn fun w hw => pt_mem x hw
  -- the smeared function vanishes in the upper half plane
  have smear (h : Fin k → Test) (hh : ∀ j, HasCompactSupport (h j)) :
      ∫ x : Fin k → E4, D (pt x I) * ∏ j, h j (x j) = 0 := by
    refine radial_unique (g := fun w => ∫ x : Fin k → E4, D (pt x w) * ∏ j, h j (x j))
      (fun w hw => (holo_int volume upper_open (fun x w => D (pt x w)) Kc Kd _ (Hc h) (Hs h hh)
        hw).differentiableAt.differentiableWithinAt) (fun s => ?_) (w := I) (by simp)
    let v (j : Fin k) : E4 := EuclideanSpace.single 0 (s * j.val)
    have := h0 (fun j => (h j).compSubConstCLM ℂ (v j)) fun j => by
      have : HasCompactSupport ((h j : E4 → ℂ) ∘ (Homeomorph.subRight (v j))) :=
        (hh j).comp_homeomorph _
      exact this
    refine this.congr fun ε => ?_
    rw [← integral_add_right_eq_self _ v]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]
    congr 2
    funext j μ
    by_cases hμ : μ = 0
    · subst hμ; simp [pt, v]; ring
    · simp [pt, v, hμ]
  -- hence `D` vanishes on one real slice
  have slice (x₀ : Fin k → E4) : D (pt x₀ I) = 0 := by
    by_contra v0
    have cf : Continuous fun x : Fin k → E4 => D (pt x I) :=
      Kc.comp_continuous (f := fun x => (x, I)) (by fun_prop) fun x => ⟨mem_univ _, by simp [upper]⟩
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := x₀)) (‖D (pt x₀ I)‖ / 2)
      (half_pos (norm_pos_iff.mpr v0))
    let b (j : Fin k) : ContDiffBump (x₀ j) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
    have bc (j) : HasCompactSupport fun y => ((b j y : ℝ) : ℂ) :=
      (b j).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
    let h (j : Fin k) : Test := (bc j).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((b j).contDiff (n := ⊤)))
    have hb (j y) : h j y = ((b j y : ℝ) : ℂ) := rfl
    have z := smear h bc
    have pr (x : Fin k → E4) : ∏ j, h j (x j) = ((∏ j, b j (x j) : ℝ) : ℂ) := by
      simp only [hb, Complex.ofReal_prod]
    simp only [pr] at z
    refine v0 (peak volume (f := fun x : Fin k → E4 => D (pt x I)) (φ := fun x => ∏ j, b j (x j))
      (fun x => Finset.prod_nonneg fun j _ => (b j).nonneg)
      (Integrable.fintype_prod fun j => (b j).integrable) ?_ ?_ (fun x hx => ?_) z)
    · simp only [← pr]
      exact (cf.mul (Hc h)).integrable_of_hasCompactSupport (Hs h bc).mul_left
    · rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E4) (fun j y => b j y)]
      exact Finset.prod_pos fun j _ => (b j).integral_pos
    · rw [← dist_eq_norm]
      refine (hρ ((dist_pi_lt_iff ρ0).mpr fun j => ?_)).le
      have : x j ∈ Function.support (b j) := (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_univ j)
      rwa [(b j).support_eq] at this
  -- and on the tube, along lines
  intro z hz
  let x₀ : Fin k → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => (z j μ).re
  let y : Fin k → Fin 4 → ℂ := fun j μ => (((z j μ).im - if μ = 0 then (j.val : ℝ) else 0 : ℝ) : ℂ)
  let l (w : ℂ) : Fin k → Fin 4 → ℂ := pt x₀ I + w • y
  have lI : l I = z := by
    funext j μ
    by_cases hμ : μ = 0
    · subst hμ; apply Complex.ext <;> simp [l, pt, x₀, y]
    · apply Complex.ext <;> simp [l, pt, x₀, y, hμ]
  have l0 : l 0 = pt x₀ I := by simp [l]
  have lr (t : ℝ) : D (l t) = 0 := by
    have : l t = pt (fun j => x₀ j + (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => t * (y j μ).re) I := by
      funext j μ
      simp only [l, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, WithLp.equiv_symm_pi_apply,
        y, Complex.ofReal_re]
      push_cast; ring
    rw [this]; exact slice _
  have ld : Differentiable ℂ l := by
    refine (differentiable_const _).add ?_
    exact differentiable_id.smul_const y
  set U : Set ℂ := l ⁻¹' tube k
  have Uo : IsOpen U := tube_open.preimage ld.continuous
  have Uc : Convex ℝ U := by
    intro p hp q hq a b ha hb hab
    have e : l (a • p + b • q) = a • l p + b • l q := by
      have : pt x₀ I = a • pt x₀ I + b • pt x₀ I := by rw [← add_smul, hab, one_smul]
      funext j μ
      have := congrFun (congrFun this j) μ
      simp only [l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at this ⊢
      linear_combination this
    change l _ ∈ tube k
    rw [e]
    exact tube_convex hp hq ha hb hab
  have m0 : (0 : ℂ) ∈ U := by change l 0 ∈ tube k; rw [l0]; exact pt_mem _ (by simp [upper])
  have mI : I ∈ U := by change l I ∈ tube k; rw [lI]; exact hz
  have an : DifferentiableOn ℂ (D ∘ l) U := hD.comp ld.differentiableOn fun w hw => hw
  have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact k.ne' (Complex.ofReal_eq_zero.mp h)
  have := (an.analyticOnNhd Uo).eqOn_zero_of_preconnected_of_frequently_eq_zero Uc.isPreconnected m0
    (t.frequently (Frequently.of_forall fun n => lr _)) mI
  simpa [lI] using this

/-- At most one function continues given correlation functions. -/
theorem continues_unique {T : Theory} {V : Fin k → T.L} {F G : (Fin k → Fin 4 → ℂ) → ℂ}
    (hF : Continues T V F) (hG : Continues T V G) : EqOn F G (tube k) := by
  have e (x : Fin k → E4) (ε : ℝ) :
      (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) = pt x (ε * I) := by
    funext j μ
    by_cases h : μ = 0
    · simp [pt, h]; ring
    · simp [pt, h]
  have i {F : (Fin k → Fin 4 → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (tube k)) (h : Fin k → Test)
      (hh : ∀ j, HasCompactSupport (h j)) {ε : ℝ} (ε0 : 0 < ε) :
      Integrable fun x : Fin k → E4 => F (pt x (ε * I)) * ∏ j, h j (x j) := by
    refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ ?_) (HasCompactSupport.mul_left ?_)
    · exact hF.continuousOn.comp_continuous
        (pt_cont.comp (f := fun x : Fin k → E4 => (x, (ε * I : ℂ))) (by fun_prop)) fun x =>
        pt_mem x (by simpa [upper] using ε0)
    · exact continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)
    · refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun j => (hh j).isCompact) fun x hx j _ => subset_tsupport _ fun h' => hx ?_
      exact Finset.prod_eq_zero (Finset.mem_univ j) h'
  intro z hz
  refine sub_eq_zero.mp (tube_unique (D := fun z => F z - G z) (hF.1.sub hG.1) (fun h hh => ?_) hz)
  have := (hF.2 h hh).sub (hG.2 h hh)
  simp only [e, sub_self] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_sub (i hF.1 h hh hε) (i hG.1 h hh hε)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)

/-- Euclidean points in the order of time lie in the tube. -/
theorem euclid_mem {x : Fin k → E4} (hx : ∀ i j, i < j → x i 0 < x j 0) : euclid x ∈ tube k := by
  intro i j h
  have := hx i j (Fin.lt_def.mpr (by omega))
  have a : (euclid x j 0 - euclid x i 0).im = x j 0 - x i 0 := by simp [euclid]
  have b (s : Fin 3) : (euclid x j s.succ - euclid x i s.succ).im = 0 := by
    simp [euclid, Fin.succ_ne_zero]
  rw [a]
  simp only [b]
  exact ⟨by linarith, by simpa using pow_pos (sub_pos.mpr this) 2⟩

/-- The Euclidean correlation functions at ordered times are determined by the theory. -/
theorem continues_unique_euclid {T : Theory} {V : Fin k → T.L} {F G : (Fin k → Fin 4 → ℂ) → ℂ}
    (hF : Continues T V F) (hG : Continues T V G) {x : Fin k → E4}
    (hx : ∀ i j, i < j → x i 0 < x j 0) : F (euclid x) = G (euclid x) :=
  continues_unique hF hG (euclid_mem hx)

/-- The numbers in the lattice limit do not depend on the choice of the continuation. -/
theorem corr_unique {T : Theory} {V : Fin k → T.L} {F G : (Fin k → Fin 4 → ℂ) → ℂ}
    (hF : Continues T V F) (hG : Continues T V G) {f : Fin k → Test} (hf : TimeOrdered f) :
    ∫ x : Fin k → E4, F (euclid x) * ∏ j, f j (x j) =
      ∫ x : Fin k → E4, G (euclid x) * ∏ j, f j (x j) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : ∏ j, f j (x j) = 0
  · simp only [h, mul_zero]
  · have s (j) : x j ∈ tsupport (f j) :=
      subset_tsupport _ (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j))
    simp only [continues_unique_euclid hF hG fun i j hij => hf.2 i j hij _ (s i) _ (s j)]

end LatticeGap

