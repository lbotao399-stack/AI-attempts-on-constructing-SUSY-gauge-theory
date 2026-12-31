import TargetReconstruction.Rotation.CircleAxes

/-! # Finite Fourier support and polynomial restrictions of stress pairs -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate Real
noncomputable section
namespace Arc


private lemma planar_apply {i j : Fin 4} (h : i ≠ j) (v : Space) (t : ℝ) (k : Fin 4) :
    moved (planar i j t) v k = if k = i then Real.cos t * v i - Real.sin t * v j
      else if k = j then Real.cos t * v j + Real.sin t * v i else v k := by
  change (∑ l, planar i j t k l * v l) = _
  have aux (a b : Fin 4) (ne : a ≠ b) (c s : ℝ) :
      (∑ l, (if l = a then c else if l = b then s else 0) * v l) = c * v a + s * v b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sum_eq_single b]
    · simp [ne.symm]
    · intro l hl hb
      simp [(Finset.mem_erase.mp hl).1, hb]
    · simp [ne.symm]
  by_cases hi : k = i
  · simpa [hi, planar, sub_eq_add_neg] using aux i j h (Real.cos t) (-Real.sin t)
  by_cases hj : k = j
  · simpa [hj, planar, h.symm] using aux j i h.symm (Real.cos t) (Real.sin t)
  simp [planar, hi, hj, ite_mul]

private lemma shift {M : ℕ} {f : ℝ → ℂ} (u : ℝ)
    (h : Trigonometric M (fun t => f (t - u))) : Trigonometric M f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun n => c n * cexp (I * n * u), fun t => ?_⟩
  have e := hc (t + u)
  simp only [add_sub_cancel_right, ofReal_add, mul_add, exp_add] at e
  rw [e]
  apply Finset.sum_congr rfl
  intros
  ring

private lemma orbit {K : Pair} {M : ℕ} (h : StressPair K) (hg : Growth K M)
    (a b c l : Fin 4) (r : ℝ) (i j : Fin 4) (ne : i ≠ j) (y : Space) :
    Trigonometric M fun t => K a b c l (r • moved (planar i j t) y) := by
  let v : ℂ := ⟨r * y i, r * y j⟩
  let x := fun t => r • moved (planar i j t) y
  have fst (t) : x t i = Real.cos t * v.re - Real.sin t * v.im := by
    simp [x, planar_apply ne, v]
    ring
  have snd (t) : x t j = Real.cos t * v.im + Real.sin t * v.re := by
    simp [x, planar_apply ne, ne.symm, v]
    ring
  have fixed (k) (hi : k ≠ i) (hj : k ≠ j) (t) : x t k = r * y k := by
    simp [x, planar_apply ne, hi, hj]
  by_cases hv : v = 0
  · have ex (t : ℝ) : x t = x 0 := by
      ext k
      by_cases hi : k = i
      · simp [hi, fst, hv]
      by_cases hj : k = j
      · simp [hj, snd, hv]
      rw [fixed k hi hj, fixed k hi hj]
    refine ⟨fun n => if n = 0 then K a b c l (x 0) else 0, fun t => ?_⟩
    change K a b c l (x t) = _
    simp [ex t, ite_mul]
  have hp := norm_pos_iff.mpr hv
  have cs : ‖v‖ * Real.cos v.arg = v.re := by rw [cos_arg hv, mul_div_cancel₀ _ hp.ne']
  have sn : ‖v‖ * Real.sin v.arg = v.im := by rw [sin_arg, mul_div_cancel₀ _ hp.ne']
  have hx : Curve (fun t => x (t - v.arg)) i j ‖v‖ ‖v‖ := by
    refine ⟨ne, hp, abs_of_pos hp, ?_, ?_, ?_⟩
    · intro t
      rw [fst, Real.cos_sub, Real.sin_sub, ← cs, ← sn]
      linear_combination ‖v‖ * Real.cos t * Real.sin_sq_add_cos_sq v.arg
    · intro t
      rw [snd, Real.cos_sub, Real.sin_sub, ← cs, ← sn]
      linear_combination ‖v‖ * Real.sin t * Real.sin_sq_add_cos_sq v.arg
    · intro k hi hj t
      rw [fixed k hi hj, fixed k hi hj]
  exact shift v.arg (on_circle h hg hx a b c l)

open MvPolynomial in
private lemma scale (p : MvPolynomial (Fin 4) ℂ) (r : ℝ) :
    ∃ q : MvPolynomial (Fin 4) ℂ, q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Space, at' q (fun i => x i) = at' p (fun i => ↑(r * x i)) := by
  let c (d : Fin 4 →₀ ℕ) := p.coeff d * ∏ i ∈ d.support, (r : ℂ) ^ d i
  refine ⟨∑ d ∈ p.support, monomial d (c d), totalDegree_finsetSum_le
    (fun d hd => (totalDegree_monomial_le d _).trans (le_totalDegree hd)), ?_⟩
  intro x
  unfold at'
  rw [map_sum, eval_eq _ p]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial]
  simp [c, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, mul_assoc]

end Arc

theorem circleFinite : CircleFinite := Arc.finiteArcs

theorem pairFinite_of (h : FiniteHarmonics) : PairFinite := by
  intro K hk
  obtain ⟨M, hg⟩ := Arc.growth hk
  obtain ⟨D, hd⟩ := h M
  refine ⟨D, ?_⟩
  intro a b c l r hr
  have hc : ContinuousOn (fun y => K a b c l (r • y)) (Metric.sphere 0 1) := by
    apply (hk.smooth a b c l).continuousOn.comp (by fun_prop : ContinuousOn (fun y : Space => r • y) _)
    intro y hy
    have hy' : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
    exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [hy']; norm_num))
  obtain ⟨p, hp, ep⟩ := hd _ hc (fun i j ne y _ => Arc.orbit hk hg a b c l r i j ne y)
  obtain ⟨q, hq, eq⟩ := Arc.scale p r⁻¹
  refine ⟨q, hq.trans hp, fun x hx => ?_⟩
  have e : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hx, inv_mul_cancel₀ hr.ne']
  rw [eq]
  simpa only [smul_inv_smul₀ hr.ne', PiLp.smul_apply, smul_eq_mul] using ep _ e

end
end TargetReconstruction.Rotation
