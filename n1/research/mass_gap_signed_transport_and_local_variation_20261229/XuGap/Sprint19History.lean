import XuGap.Sprint19JointEntropy

/-!
# Transport on a single gauge history

The reference on histories has Lebesgue marginal in the active physical
variables. All other coordinates can depend on those variables through
one common conditional probability kernel. There is no factorization
hypothesis on masks, shared instructions or repeated reads.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real

variable {I Ω E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure History (I Ω : Type*) [Fintype I] [MeasurableSpace Ω] where
  base : Measure Ω
  coord : Ω → I → ℝ
  marginal : MeasurePreserving coord base volume

namespace History
variable (H : History I Ω) (A P : Chart I) {a : ℝ}

def density (A : Chart I) (a : ℝ) (z : Ω) : ℝ := A.pdf a (H.coord z)

def read (A : Chart I) (a : ℝ) (F : Ω → E) : E :=
  ∫ z, H.density A a z • F z ∂H.base

def second (A : Chart I) (a : ℝ) (F : Ω → E) : ℝ :=
  ∫ z, H.density A a z * ‖F z‖ ^ 2 ∂H.base

def change (A P : Chart I) (a : ℝ) (F G : Ω → E) : ℝ :=
  ∫ z, overlap (H.density A a z) (H.density P a z) * ‖F z - G z‖ ∂H.base

structure FiniteRead (A : Chart I) (a : ℝ) (F : Ω → E) : Prop where
  measurable : AEStronglyMeasurable F H.base
  square : Integrable (fun z => H.density A a z * ‖F z‖ ^ 2) H.base

/-- One auxiliary draw for the entire list. Its law on tags can be correlated. -/
def withTags (I : Type*) [Fintype I] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    History I ((I → ℝ) × Ω) where
  base := volume.prod ν
  coord := Prod.fst
  marginal := ⟨measurable_fst, by simp⟩

omit [DecidableEq I] in
theorem pull {f : (I → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (fun z => f (H.coord z)) H.base ∧
      (∫ z, f (H.coord z) ∂H.base) = ∫ x, f x := by
  refine ⟨(H.marginal.integrable_comp hf.aestronglyMeasurable).mpr hf, ?_⟩
  have e : Integrable f (H.base.map H.coord) := by rw [H.marginal.map_eq]; exact hf
  rw [← integral_map H.marginal.measurable.aemeasurable e.aestronglyMeasurable,
    H.marginal.map_eq]

theorem positive (ha : 0 < a) (z : Ω) : 0 < H.density A a z := A.pdf_pos ha _

theorem normalized (ha : 0 < a) : (∫ z, H.density A a z ∂H.base) = 1 :=
  (H.pull (A.pdf_integrable ha)).2.trans (A.pdf_normalized ha)

theorem joint (ha : 0 < a) :
    Integrable (fun z => jeff (H.density A a z) (H.density P a z)) H.base ∧
    (∫ z, jeff (H.density A a z) (H.density P a z) ∂H.base) = A.divergence P a := by
  obtain ⟨h, e⟩ := A.joint_entropy P ha
  exact ⟨(H.pull h).1, (H.pull h).2.trans e⟩

variable {H A P} {F G : Ω → E}

theorem FiniteRead.first (h : H.FiniteRead A a F) (ha : 0 < a) :
    Integrable (fun z => H.density A a z • F z) H.base := by
  have hi : Integrable (H.density A a) H.base := (H.pull (A.pdf_integrable ha)).1
  refine (hi.add h.square).mono' (hi.aestronglyMeasurable.smul h.measurable) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hp := H.positive A ha z
  simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg hp.le]
  have e : ‖F z‖ ≤ 1 + ‖F z‖ ^ 2 := by linarith only [sq_nonneg (‖F z‖ - 1 / 2)]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left e hp.le

theorem FiniteRead.overlap_integrable (h : H.FiniteRead A a F)
    (h' : H.FiniteRead P a G) (ha : 0 < a) :
    Integrable (fun z => overlap (H.density A a z) (H.density P a z) * ‖F z - G z‖) H.base := by
  have mp : Measurable (H.density A a) :=
    (A.continuous_pdf a).measurable.comp H.marginal.measurable
  have mq : Measurable (H.density P a) :=
    (P.continuous_pdf a).measurable.comp H.marginal.measurable
  have mo : Measurable (fun z => overlap (H.density A a z) (H.density P a z)) :=
    ((measurable_const.mul mp).mul mq).div (mp.add mq)
  refine (((h.first ha).norm.add (h'.first ha).norm).const_mul 2).mono'
    (mo.aestronglyMeasurable.mul (h.measurable.sub h'.measurable).norm) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hp := H.positive A ha z
  have hq := H.positive P ha z
  have h0 : 0 ≤ overlap (H.density A a z) (H.density P a z) := by unfold overlap; positivity
  have ep : overlap (H.density A a z) (H.density P a z) ≤ 2 * H.density A a z := by
    unfold overlap
    rw [div_le_iff₀ (add_pos hp hq)]
    nlinarith only [sq_nonneg (H.density A a z)]
  have eq : overlap (H.density A a z) (H.density P a z) ≤ 2 * H.density P a z := by
    unfold overlap
    rw [div_le_iff₀ (add_pos hp hq)]
    nlinarith only [sq_nonneg (H.density P a z)]
  simp only [Real.norm_of_nonneg (mul_nonneg h0 (norm_nonneg _)), Pi.add_apply,
    norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h0).trans ?_
  rw [mul_add, mul_add 2, ← mul_assoc 2, ← mul_assoc 2 (H.density P a z)]
  exact add_le_add (mul_le_mul_of_nonneg_right ep (norm_nonneg _))
    (mul_le_mul_of_nonneg_right eq (norm_nonneg _))

theorem compare (ha : 0 < a) (h : H.FiniteRead A a F) (h' : H.FiniteRead P a G)
    {B : ℝ} (hb : A.divergence P a ≤ B) :
    ‖H.read A a F - H.read P a G‖ ≤
      √(B / 2 * (H.second A a F + H.second P a G)) + H.change A P a F G := by
  unfold second
  rw [← integral_add h.square h'.square]
  exact signed_price (H.positive A ha) (H.positive P ha) (h.first ha) (h'.first ha)
    (h.overlap_integrable h' ha) (h.square.add h'.square) (H.joint A P ha).1
    ((H.joint A P ha).2.le.trans hb)

/-- Twice the total variation distance of the *joint* reference probabilities. -/
theorem l1_price (H : History I Ω) (A P : Chart I) (ha : 0 < a)
    {B : ℝ} (hb : A.divergence P a ≤ B) :
    (∫ z, |H.density A a z - H.density P a z| ∂H.base) ≤ √B := by
  have hp : Integrable (H.density A a) H.base := (H.pull (A.pdf_integrable ha)).1
  have hq : Integrable (H.density P a) H.base := (H.pull (P.pdf_integrable ha)).1
  have hd : Integrable (fun z => |H.density A a z - H.density P a z|) H.base :=
    (hp.sub hq).abs
  obtain ⟨hj, ej⟩ := H.joint A P ha
  rw [show B = B / 2 * 2 by ring]
  apply optimize_price (by norm_num)
  intro t ht
  have e := integral_mono (hd.const_mul (2 * t)) ((hj.div_const 2).add
    ((hp.add hq).const_mul (t ^ 2))) (fun z => by
      simpa only [smul_eq_mul, mul_one, sub_self, norm_zero, mul_zero, sub_zero,
        Real.norm_eq_abs, abs_one, one_pow, Pi.add_apply] using
        pointwise_price (H.positive A ha z) (H.positive P ha z) ht (1 : ℝ) 1)
  have hi : Integrable (fun z => H.density A a z + H.density P a z) H.base := hp.add hq
  simp only [Pi.add_apply] at e
  rw [integral_const_mul, integral_add (hj.div_const 2) (hi.const_mul (t ^ 2)),
    integral_div, ej, integral_const_mul, integral_add hp hq,
    H.normalized A ha, H.normalized P ha] at e
  linarith only [e, hb]

end History
end XuGap.Sprint19

#print axioms XuGap.Sprint19.History.withTags
#print axioms XuGap.Sprint19.History.pull
#print axioms XuGap.Sprint19.History.positive
#print axioms XuGap.Sprint19.History.normalized
#print axioms XuGap.Sprint19.History.joint
#print axioms XuGap.Sprint19.History.FiniteRead.first
#print axioms XuGap.Sprint19.History.FiniteRead.overlap_integrable
#print axioms XuGap.Sprint19.History.compare
#print axioms XuGap.Sprint19.History.l1_price
