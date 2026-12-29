import XuGap.Sprint80LogRatio

/-! # The full interval pays for the shift. The inner interval supplies the trace. -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap.Sprint80.Boxes.Source

variable {B : Boxes} (h : B.Source)
include h

theorem recursion (i l : ℕ) :
    B.u (i+B.k) l ≤ B.ρ * (B.u i (l+1) + 4*B.b * B.E i) := by
  apply csSup_le ((nonempty_Icc.mpr B.hT.le).image _)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx, heq⟩ := h.move i l x hx
  have hT := B.c_nonneg.trans B.hT.le
  have hb := B.hp.le.trans B.hb
  have hg : Integrable (fun z => 4 * B.κ i (l+1) z * B.e i (l+1) z) B.full := by
    simp_rw [mul_assoc]
    exact (h.weighted i (l+1) (h.energy i (l+1))).const_mul 4
  have hh := NativeSchwartz.originalU05ActualRatioRecursion851 (B.r (i+B.k) l)
    (B.r i (l+1)) (B.κ i (l+1)) (B.e i (l+1)) (vol (i+B.k)) (vol i) 0 B.T x y B.b
    (vol_pos _) (vol_pos _) hb hy hyx hx.2 heq (h.primitive i (l+1) y x hy hyx hx.2)
    (fun z hz => ⟨B.hp.le.trans (h.coeff i (l+1) z hz).1, (h.coeff i (l+1) z hz).2⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (h.negative i (l+1)))
  rw [vol_step, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (h.atPoint i (l+1) x hx)
    (mul_le_mul_of_nonneg_left (h.neg_le i (l+1)) (by positivity))) B.rho_nn)

theorem finiteU (i : ℕ) : BddAbove (range (B.u i)) :=
  NativeSchwartz.originalU05EnergyUniform_finite851 B.u B.E B.k B.hk B.rho_nn h.base h.recursion i

theorem stepU (i : ℕ) : B.U (i+B.k) ≤ B.ρ * (B.U i + 4*B.b * B.E i) :=
  NativeSchwartz.originalU05EnergyUniform_recur851 B.u B.E B.k B.hk B.rho_nn h.base h.recursion i

theorem zeroU : Tendsto B.U atTop (𝓝 0) :=
  NativeSchwartz.originalU05EnergyUniform_tendsto851 B.u B.E B.k B.hk B.rho_nn B.rho_lt
    h.u_nn h.base h.recursion h.neg_zero

theorem innerTrace (i l : ℕ) :
    |∫ x, 4 * B.κ i l x * B.e i l x ∂B.inner| ≤ B.u i l := by
  have ht : B.T ∈ B.J := right_mem_Icc.mpr B.hT.le
  have hc : B.c ∈ B.J := left_mem_Icc.mpr B.hT.le
  have ht' := h.primitive i l B.c B.T B.c_nonneg B.hT.le le_rfl
  rw [intervalIntegral.integral_of_le B.hT.le, ← integral_Icc_eq_integral_Ioc] at ht'
  rw [← ht', abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr ((h.atPoint i l B.c hc).trans
    (le_add_of_nonneg_left (h.v_nn i l B.T ht))),
    (sub_le_self _ (h.v_nn i l B.c hc)).trans (h.atPoint i l B.T ht)⟩

theorem abs_le_cost (i l : ℕ) : (∫ x, |B.e i l x| ∂B.inner) ≤ B.cost i := by
  have hb := B.hp.le.trans B.hb
  have hp := B.hp
  have hneg : (∫ x, B.negE i l x ∂B.inner) ≤ B.E i :=
    (integral_mono_measure B.inner_le (Eventually.of_forall fun _ => le_max_right _ _)
      (h.negative i l)).trans (h.neg_le i l)
  have hu : B.u i l ≤ B.U i := le_csSup (h.finiteU i) ⟨l,rfl⟩
  have hκ : ∀ᵐ x ∂B.inner, B.p ≤ B.κ i l x ∧ B.κ i l x ≤ B.b :=
    ae_mono B.inner_le (B.ae_good.mono fun x hx => h.coeff i l x hx.1)
  have hab := NativeSchwartz.originalU05Energy_abs_from_signed851 B.inner (B.e i l)
    (B.κ i l) hp hκ ((h.energy i l).mono_measure B.inner_le)
    ((h.weighted i l (h.energy i l)).mono_measure B.inner_le)
    ((h.weighted i l (h.negative i l)).mono_measure B.inner_le) (h.innerTrace i l)
  exact hab.trans (add_le_add (div_le_div_of_nonneg_right hu (by positivity))
    (mul_le_mul_of_nonneg_left hneg (by positivity)))

theorem cost_zero : Tendsto B.cost atTop (𝓝 0) := by
  simpa only [zero_div, mul_zero, add_zero] using
    (h.zeroU.div_const (4*B.p)).add (h.neg_zero.const_mul (1+B.b/B.p))

theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ l, (∫ x, |B.e i l x| ∂B.inner) < ε := by
  filter_upwards [h.cost_zero.eventually (eventually_lt_nhds hε)] with i hi
  exact fun l => (h.abs_le_cost i l).trans_lt hi

end XuGap.Sprint80.Boxes.Source

#print axioms XuGap.Sprint80.Boxes.Source.recursion
#print axioms XuGap.Sprint80.Boxes.Source.finiteU
#print axioms XuGap.Sprint80.Boxes.Source.stepU
#print axioms XuGap.Sprint80.Boxes.Source.zeroU
#print axioms XuGap.Sprint80.Boxes.Source.innerTrace
#print axioms XuGap.Sprint80.Boxes.Source.abs_le_cost
#print axioms XuGap.Sprint80.Boxes.Source.cost_zero
#print axioms XuGap.Sprint80.Boxes.Source.uniform
