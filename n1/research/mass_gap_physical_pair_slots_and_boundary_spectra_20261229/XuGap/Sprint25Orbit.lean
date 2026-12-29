import XuGap.Sprint25MarkedStrip

/-!
Conditional one-dimensional strip estimate along an actual SU(2) link.
The endpoints are charged separately on a cut segment and cancel exactly
on a closed orbit. All non-Haar factors belong in the flux.
-/
namespace XuGap.Sprint25
open MeasureTheory Set Filter
open scoped Topology
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section

def exitCost (V A : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if V u = V v ∧ A u = A v then 0 else max 0 (A v) + max 0 (-A u)

/-- A signed endpoint term uses only adverse exits. -/
theorem endpoint_le (V A : ℝ → ℝ) (u v L : ℝ) (p : ℝ → ℝ)
    (hv : ∀ x, 0 ≤ V x) (hb : ∀ x, 0 ≤ x → 0 ≤ p x ∧ p x ≤ L) :
    p (V v) * A v - p (V u) * A u ≤ L * exitCost V A u v := by
  unfold exitCost
  split
  · next h => rw [h.1, h.2, sub_self, mul_zero]
  rw [sub_eq_add_neg, ← mul_neg, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (hb _ (hv v)).1).trans
      (mul_le_mul_of_nonneg_right (hb _ (hv v)).2 (le_max_left _ _)))
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (hb _ (hv u)).1).trans
      (mul_le_mul_of_nonneg_right (hb _ (hv u)).2 (le_max_left _ _)))

theorem segment_strip (V A S B : ℝ → ℝ)
    (hs : ∀ t, HasDerivAt V (S t) t) (hb : ∀ t, HasDerivAt A (B t) t)
    (cs : Continuous S) (cb : Continuous B)
    (hv : ∀ t, 0 ≤ V t) (hf : ∀ t, 0 ≤ S t * A t)
    (u v : ℝ) (huv : u ≤ v) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in V ⁻¹' Icc a b, S x * A x ∂volume.restrict (Ioc u v)) ≤
      (b-a) * (exitCost V A u v + ∫ x in Ioc u v, max 0 (-B x)) := by
  have cv := continuous_iff_continuousAt.mpr (fun t => (hs t).continuousAt)
  have ca := continuous_iff_continuousAt.mpr (fun t => (hb t).continuousAt)
  let C := exitCost V A u v + ∫ x in Ioc u v, max 0 (-B x)
  have htend : Tendsto (fun t : ℝ => (b+t-(a-t)) * C) (𝓝[>] 0) (𝓝 ((b-a) * C)) := by
    have h : Continuous (fun t : ℝ => (b+t-(a-t)) * C) := by fun_prop
    simpa using h.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  apply ge_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨p, hp, hbound⟩ := roof_primitive a b t hab ht
  have ck : Continuous (roof a b t) := by unfold roof; fun_prop
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  let μ := volume.restrict (Ioc u v)
  have ci : Continuous (fun x => roof a b t (V x) * S x * A x) := ((ck.comp cv).mul cs).mul ca
  have cj : Continuous (fun x => p (V x) * B x) := (cp.comp cv).mul cb
  have hi : Integrable (fun x => roof a b t (V x) * S x * A x) μ := ci.integrableOn_Ioc
  have hj : Integrable (fun x => p (V x) * B x) μ := cj.integrableOn_Ioc
  have hd (x : ℝ) : HasDerivAt (fun z => p (V z) * A z)
      (roof a b t (V x) * S x * A x + p (V x) * B x) x :=
    ((hp _).comp x (hs x)).mul (hb x)
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := u) (b := v) (fun x _ => hd x) ((ci.add cj).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le huv, integral_add hi hj] at hz
  have hE : MeasurableSet (V ⁻¹' Icc a b) := cv.measurable measurableSet_Icc
  have hm : Integrable (fun x => S x * A x) μ := (cs.mul ca).integrableOn_Ioc
  rw [← integral_indicator hE]
  refine (integral_mono (hm.indicator hE) hi ?_).trans ?_
  · intro x
    dsimp only
    rw [mul_assoc]
    by_cases hx : V x ∈ Icc a b
    · rw [indicator_of_mem (show x ∈ V ⁻¹' Icc a b from hx)]
      have hm' : 0 ≤ min (V x - a) (b - V x) / t :=
        div_nonneg (le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) ht.le
      rw [roof, min_eq_left (by linarith : 1 ≤ 1 + min (V x - a) (b - V x) / t),
        max_eq_right zero_le_one, one_mul]
    rw [indicator_of_not_mem (show x ∉ V ⁻¹' Icc a b from hx)]
    exact mul_nonneg (le_max_left _ _) (hf x)
  have hneg : -(∫ x, p (V x) * B x ∂μ) ≤ (b+t-(a-t)) * ∫ x, max 0 (-B x) ∂μ := by
    rw [← integral_neg, ← integral_const_mul]
    have ia : Integrable (fun x => max 0 (-B x)) μ :=
      (continuous_const.max cb.neg).integrableOn_Ioc
    apply integral_mono hj.neg (ia.const_mul _)
    intro x
    dsimp only [Pi.neg_apply]
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hbound _ (hv x)).1).trans
      (mul_le_mul_of_nonneg_right (hbound _ (hv x)).2 (le_max_left _ _))
  unfold C
  rw [mul_add]
  have he := endpoint_le V A u v _ p hv hbound
  unfold μ at *
  linarith only [hz, he, hneg]

variable {n : ℕ} {e : Link n} {g : ℝ → SU2}

/-- For a closed one-link orbit the boundary terms cancel, even if the
flux has nonzero values at both ends. -/
theorem orbit_strip (cg : Continuous g) (U : Config n)
    (V A : LinkJet e g) (hv : ∀ X, 0 ≤ V.f X) (hf : ∀ X, 0 ≤ V.d X * A.f X)
    (u v : ℝ) (huv : u ≤ v) (hg : g u = g v) (a b : ℝ) (hab : a ≤ b) :
    let Y := fun t => shiftLink e (g t) U
    (∫ t in (V.f ∘ Y) ⁻¹' Icc a b, V.d (Y t) * A.f (Y t) ∂volume.restrict (Ioc u v)) ≤
      (b-a) * ∫ t in Ioc u v, max 0 (-A.d (Y t)) := by
  let Y := fun t => shiftLink e (g t) U
  have cy : Continuous Y := by
    apply continuous_pi
    intro i
    by_cases h : i = e
    · simp only [Y, shiftLink_apply, h, if_true]
      exact cg.mul continuous_const
    simp only [Y, shiftLink_apply, h, if_false]
    exact continuous_const
  have h := segment_strip (V.f ∘ Y) (A.f ∘ Y) (V.d ∘ Y) (A.d ∘ Y)
    (V.along U) (A.along U) (V.cd.comp cy) (A.cd.comp cy)
    (fun t => hv (Y t)) (fun t => hf (Y t)) u v huv a b hab
  have hy : Y u = Y v := by unfold Y; rw [hg]
  have hz : exitCost (V.f ∘ Y) (A.f ∘ Y) u v = 0 := by
    simp [exitCost, hy]
  rw [hz, zero_add] at h
  exact h

end
end XuGap.Sprint25
#print axioms XuGap.Sprint25.endpoint_le
#print axioms XuGap.Sprint25.segment_strip
#print axioms XuGap.Sprint25.orbit_strip
