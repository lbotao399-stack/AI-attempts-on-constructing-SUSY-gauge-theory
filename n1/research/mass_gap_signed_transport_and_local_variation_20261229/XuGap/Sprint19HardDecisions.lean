import XuGap.Sprint19WindowPrice

/-!
# Changed hard decisions

On a measurable disagreement set pay only its two native masses and the
two native second moments. Outside that set keep the actual signed change
on the same argument. In particular no continuity of a hard test is needed.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hard_price {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) (f g : E) :
    2 * t * ‖p • f - q • g‖ ≤
      jeff p q / 2 + (p + q) + t ^ 2 * (p * ‖f‖ ^ 2 + q * ‖g‖ ^ 2) := by
  have hj := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ 2 * (p - q) ^ 2).trans (jeff_control hp hq)) (add_pos hp hq)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ 2 * t)).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le]
  linarith only [hj, mul_nonneg hp.le (sq_nonneg (t * ‖f‖ - 1)),
    mul_nonneg hq.le (sq_nonneg (t * ‖g‖ - 1))]

namespace History

variable {I : Type*} [Fintype I] [DecidableEq I] (H : History I Ω)

def massOn (A : Chart I) (a : ℝ) (D : Set Ω) : ℝ :=
  ∫ z, D.indicator (H.density A a) z ∂H.base

def retained (A P : Chart I) (a : ℝ) (D : Set Ω) (F G : Ω → E) : ℝ :=
  ∫ z, Dᶜ.indicator (fun x =>
    overlap (H.density A a x) (H.density P a x) * ‖F x - G x‖) z ∂H.base

variable {H} {A P : Chart I} {a : ℝ} {F G : Ω → E} {D : Set Ω}

theorem compare_hard (ha : 0 < a) (hf : H.FiniteRead A a F) (hg : H.FiniteRead P a G)
    (hd : MeasurableSet D) {B : ℝ} (hb : A.divergence P a ≤ B) :
    ‖H.read A a F - H.read P a G‖ ≤
      √((B / 2 + (H.massOn A a D + H.massOn P a D)) * (H.second A a F + H.second P a G)) +
        H.retained A P a D F G := by
  have hp : Integrable (H.density A a) H.base := (H.pull (A.pdf_integrable ha)).1
  have hq : Integrable (H.density P a) H.base := (H.pull (P.pdf_integrable ha)).1
  obtain ⟨hj, ej⟩ := H.joint A P ha
  have hi : Integrable (fun z => ‖H.density A a z • F z - H.density P a z • G z‖)
      H.base := ((hf.first ha).sub (hg.first ha)).norm
  have hr := (hf.overlap_integrable hg ha).indicator hd.compl
  have hdens : Integrable (fun z => D.indicator (H.density A a) z + D.indicator
      (H.density P a) z) H.base := (hp.indicator hd).add (hq.indicator hd)
  have hm : Integrable (fun z => H.density A a z * ‖F z‖ ^ 2 +
      H.density P a z * ‖G z‖ ^ 2) H.base := hf.square.add hg.square
  unfold read second massOn retained
  rw [← integral_sub (hf.first ha) (hg.first ha)]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply sub_le_iff_le_add.mp
  apply optimize_price (add_nonneg
    (integral_nonneg fun z => mul_nonneg (H.positive A ha z).le (sq_nonneg _))
    (integral_nonneg fun z => mul_nonneg (H.positive P ha z).le (sq_nonneg _)))
  intro t ht
  have hsum : Integrable (fun z => jeff (H.density A a z) (H.density P a z) / 2 +
      (D.indicator (H.density A a) z + D.indicator (H.density P a) z)) H.base :=
    (hj.div_const 2).add hdens
  have h := integral_mono ((hi.sub hr).const_mul (2 * t))
    (hsum.add (hm.const_mul (t ^ 2))) (fun z => by
      by_cases hz : z ∈ D
      · simpa only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem hz,
          Set.indicator_of_not_mem (show z ∉ Dᶜ by exact fun e => e hz), sub_zero] using
          hard_price (H.positive A ha z) (H.positive P ha z) ht (F z) (G z)
      · simpa only [Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem (show z ∈ Dᶜ from hz),
          Set.indicator_of_not_mem hz, add_zero] using
          pointwise_price (H.positive A ha z) (H.positive P ha z) ht (F z) (G z))
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_const_mul, integral_sub hi hr, integral_add hsum (hm.const_mul (t ^ 2)),
    integral_add (hj.div_const 2) hdens, integral_div, ej,
    integral_add (hp.indicator hd) (hq.indicator hd), integral_const_mul,
    integral_add hf.square hg.square] at h
  exact h.trans (add_le_add_right
    (add_le_add_right (div_le_div_of_nonneg_right hb (by norm_num)) _) _)

omit [NormedSpace ℝ E] in
theorem retained_zero (H : History I Ω) (A P : Chart I) (a : ℝ)
    (he : ∀ z ∉ D, F z = G z) : H.retained A P a D F G = 0 := by
  unfold retained
  have h : Dᶜ.indicator (fun x =>
      overlap (H.density A a x) (H.density P a x) * ‖F x - G x‖) = 0 := by
    funext x
    by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, he x hx]
  rw [h]
  simp

end History
end XuGap.Sprint19

#print axioms XuGap.Sprint19.hard_price
#print axioms XuGap.Sprint19.History.massOn
#print axioms XuGap.Sprint19.History.retained
#print axioms XuGap.Sprint19.History.compare_hard
#print axioms XuGap.Sprint19.History.retained_zero
