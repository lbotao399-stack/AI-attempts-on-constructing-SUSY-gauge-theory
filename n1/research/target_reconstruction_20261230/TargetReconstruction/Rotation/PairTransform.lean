import TargetReconstruction.Rotation.PairBump
import TargetReconstruction.Rotation.PairSmear

/-! # The smeared norm as an integral of a square -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

def wave (h : Test) (ε : ℝ) (q x : Space) := h x * weight 3 (ε/2 - x 3) (-x) q

private lemma product (h : Test) (ε : ℝ) (q x y : Space) :
    let z := flip x - y + (2*ε) • axis 3
    conj (h x) * h y * weight 3 (z 3 - ε) z q = conj (wave h ε q x) * wave h ε q y := by
  let z := flip x - y + (2*ε) • axis 3
  have t : z 3 = -x 3 - y 3 + 2*ε := by simp [z]
  have d : (∑ i ∈ Finset.univ.erase (3 : Fin 4), z i * q i) =
      (∑ i ∈ Finset.univ.erase (3 : Fin 4), (-y) i * q i) -
      (∑ i ∈ Finset.univ.erase (3 : Fin 4), (-x) i * q i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have a := (Finset.mem_erase.mp hi).1
    simp [z,spatial _ a,ax' _ a]; ring
  change conj (h x) * h y * weight 3 (z 3 - ε) z q = _
  have e : weight 3 (z 3 - ε) z q =
      conj (weight 3 (ε/2 - x 3) (-x) q) * weight 3 (ε/2 - y 3) (-y) q := by
    unfold weight
    rw [t,d,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_add,map_neg,map_mul,conj_ofReal,conj_I]
    push_cast
    ring
  rw [e,wave,wave,map_mul]; ring

private lemma wave_bound {h : Test} {ε : ℝ} (hs : ∀ x ∈ tsupport h, |x 3| ≤ ε/2)
    {q : Space} (hq : q ∈ ConeAt 3) (x : Space) : ‖wave h ε q x‖ ≤ ‖h x‖ := by
  by_cases a : h x = 0
  · simp [wave,a]
  rw [wave,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (wb (sub_nonneg.mpr (abs_le.mp (hs x (subset_tsupport _ a))).2) _ hq)

def square (h : Test) (ε : ℝ) (q : Space) : ℝ := ‖∫ x, wave h ε q x‖^2

lemma transform {m : Measure Space} [IsFiniteMeasure m] (hm : m (ConeAt 3)ᶜ = 0)
    {ε : ℝ} {v : V}
    (hf : ∀ x : Space, ε ≤ x 3 → kernel o G v v x = ∫ q, weight 3 (x 3 - ε) x q ∂m)
    {h : Test} (hs : ∀ x ∈ tsupport h, |x 3| ≤ ε/2) :
    Integrable (square h ε) m ∧ ‖smear o G v h ε‖ = ∫ q, square h ε q ∂m := by
  let F (z : Space × Space) (q : Space) := conj (wave h ε q z.1) * wave h ε q z.2
  have int : Integrable (Function.uncurry F) (volume.prod m) := by
    have b : Integrable (fun z : (Space × Space) × Space => ‖h z.1.1‖ * ‖h z.1.2‖ * (1:ℝ))
        (volume.prod m) := (h.integrable.norm.mul_prod h.integrable.norm).mul_prod (integrable_const _)
    apply b.mono'
    · have c : Continuous (Function.uncurry F) := by
        unfold F wave weight Function.uncurry
        fun_prop
      exact c.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (cone_ae hm)] with z hz
    simp only [Function.uncurry,F,norm_mul,Complex.norm_conj,mul_one]
    exact mul_le_mul (wave_bound hs hz _) (wave_bound hs hz _) (norm_nonneg _) (norm_nonneg _)
  have eq (q : Space) : (∫ z, F z q) = (square h ε q : ℂ) := by
    rw [show (∫ z, F z q) = _ from integral_prod_mul
      (fun x => conj (wave h ε q x)) (wave h ε q), integral_conj, Complex.conj_mul']
    simp [square]
  have sq : Integrable (square h ε) m := by
    have i : Integrable (fun q => ∫ z, F z q) m := int.integral_prod_right
    have ir : Integrable (fun q => (∫ z, F z q).re) m := i.re
    simpa only [eq,ofReal_re] using ir
  refine ⟨sq,?_⟩
  have sm : smear o G v h ε = ∫ z, ∫ q, F z q ∂m := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hx : h z.1 = 0
    · simp [F,wave,hx]
    by_cases hy : h z.2 = 0
    · simp [F,wave,hy]
    have ht : ε ≤ (flip z.1 - z.2 + (2*ε) • axis 3) 3 := by
      simp only [PiLp.add_apply,PiLp.sub_apply,time,ax]
      linarith [(abs_le.mp (hs z.1 (subset_tsupport _ hx))).2,
        (abs_le.mp (hs z.2 (subset_tsupport _ hy))).2]
    dsimp only
    rw [hf _ ht, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => product h ε q z.1 z.2)
  rw [sm,integral_integral_swap int]
  simp only [eq]
  have eq' : ∫ q, (square h ε q : ℂ) ∂m = ((∫ q, square h ε q ∂m : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := square h ε)
  rw [eq', norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (integral_nonneg (f := square h ε) fun _ => sq_nonneg _)

private lemma phase {x q : Space} {L : ℝ} (hx : ‖x‖ * L ≤ 1/4)
    (hq : q ∈ ConeAt 3) (hl : q 3 ≤ L) :
    |∑ i ∈ Finset.univ.erase (3 : Fin 4), (-x) i * q i| ≤ 1 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have d (i : Fin 4) : |(-x) i * q i| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul (show |(-x) i| ≤ ‖x‖ by simpa using PiLp.norm_apply_le (-x) i)
      ((cone_coord hq i).trans hl) (abs_nonneg _) (norm_nonneg _)).trans hx
  apply (Finset.sum_le_sum (fun i _ => d i)).trans
  norm_num [Finset.card_erase_of_mem]

lemma lower {h : Test} {ε L : ℝ} (b : Bump h L) (hL : 1 ≤ L) (he : 1 ≤ ε * L)
    {q : Space} (hq : q ∈ ConeAt 3) (hl : q 3 ≤ L) :
    (Real.exp (-(ε * q 3)) * Real.cos 1 * (L^4)⁻¹)^2 ≤ square h ε q := by
  have hs := small_time b hL he
  have cp := Real.cos_one_pos
  have hi : Integrable (wave h ε q) := by
    apply h.integrable.norm.mono'
    · exact (show Continuous (wave h ε q) by unfold wave weight; fun_prop).aestronglyMeasurable
    exact Eventually.of_forall (wave_bound hs hq)
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (Complex.re_le_norm _)
  rw [← b.mass, ← integral_const_mul, ← show ∫ x, (wave h ε q x).re =
    (∫ x, wave h ε q x).re from integral_re hi]
  apply integral_mono (h.integrable.re.const_mul _) hi.re
  intro x
  by_cases hx : h x = 0
  · simp [wave,hx]
  have hxs := subset_tsupport _ hx
  have ht := (abs_le.mp (hs x hxs)).1
  have e : Real.exp (-(ε*q 3)) ≤ Real.exp (-((ε/2-x 3)*q 3)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hq.1))
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
    (phase (b.small x hxs) hq hl)
  rw [Real.cos_abs] at c
  change _ * (h x).re ≤ (wave h ε q x).re
  rw [wave, b.real x, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, weight, Complex.exp_re]
  simp only [add_re,neg_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_zero,
    add_zero,add_im,neg_im,neg_zero,mul_im,one_mul,zero_add]
  rw [mul_comm (Real.exp _ * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul e c cp.le (Real.exp_pos _).le) (b.pos x)

end
end TargetReconstruction.Rotation.Pair
