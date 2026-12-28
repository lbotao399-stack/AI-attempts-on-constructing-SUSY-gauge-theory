import XuGap.ActualComplexBand
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace
namespace XuGap
def actualSemiSymbol (z : ℂ) (p : FourMomentum) : ℂ :=
  Complex.exp (Complex.I*z*(max p.1 0:ℝ))

theorem actualSemiSymbol_unit (z : ℂ) (hz : 0 ≤ z.im) (p : FourMomentum) :
    ‖actualSemiSymbol z p‖≤1 := by
  rw [actualSemiSymbol,Complex.norm_exp]
  have hh : (Complex.I*z*(max p.1 0:ℝ)).re = -z.im*max p.1 0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hh,← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (le_max_right _ _))

theorem actualSemiSymbol_bounded (z : ℂ) (hz : 0 ≤ z.im) : BoundedSymbol (actualSemiSymbol z) :=
  ⟨Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_fst.max measurable_const))),1,actualSemiSymbol_unit z hz⟩
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

def actualSemi (z : ℂ) := T.read (actualSemiSymbol z)

omit [CompleteSpace H] in
theorem actualSemi_norm (z : ℂ) (hz : 0 ≤ z.im) : ‖actualSemi T z‖≤1 := by
  apply T.cost (actualSemiSymbol_bounded z hz)
  exact actualSemiSymbol_unit z hz

omit [CompleteSpace H] in
theorem actualSemi_cut (z : ℂ) (hz : 0 ≤ z.im) (E : ℝ) :
    actualSemi T z*T.cut E = T.read (actualComplexBandSymbol E (fun p => max p.1 0) z) := by
  unfold actualSemi JointSpectrum.cut
  rw [← T.mul (actualSemiSymbol_bounded z hz) (energySymbol_bounded E)]
  rfl

omit [CompleteSpace H] in
theorem actualSemi_tail (z : ℂ) (hz : 0 ≤ z.im) (E : ℝ) (he : 0 ≤ E) :
    ‖actualSemi T z-T.read (actualComplexBandSymbol E (fun p => max p.1 0) z)‖ ≤
      Real.exp (-z.im*E) := by
  let a : FourMomentum → ℝ := fun p => max p.1 0
  have hM : ∀ p, p.1≤E → ‖a p‖≤E := fun p hp => by
    change ‖max p.1 0‖≤E
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le hp he
  unfold actualSemi
  rw [← T.sub (actualSemiSymbol_bounded z hz) (actualComplexBandSymbol_bounded E a E
    (measurable_fst.max measurable_const) hM he z)]
  apply T.cost ((actualSemiSymbol_bounded z hz).diff (actualComplexBandSymbol_bounded E a E
    (measurable_fst.max measurable_const) hM he z))
  intro p
  by_cases h : p.1≤E
  · simp [a,actualSemiSymbol,actualComplexBandSymbol,energySymbol,h,Real.exp_nonneg]
  · simp only [actualSemiSymbol,actualComplexBandSymbol,energySymbol,if_neg h,mul_zero,sub_zero,Complex.norm_exp]
    have hh : (Complex.I*z*(max p.1 0:ℝ)).re = -z.im*max p.1 0 := by
      simp [Complex.mul_re,Complex.mul_im]
    rw [hh]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt ((lt_of_not_ge h).trans_le (le_max_left _ _))) (neg_nonpos.mpr hz))

omit [CompleteSpace H] in
theorem actualTimeBand_entire (E : ℝ) (he : 0 ≤ E) :
    Differentiable ℂ (fun z : ℂ => T.read (actualComplexBandSymbol E (fun p => max p.1 0) z)) :=
  actualComplexBand_entire T E _ E (measurable_fst.max measurable_const)
    (fun p hp => by rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le hp he) he

theorem actualSemi_holomorphic : DifferentiableOn ℂ (actualSemi T) {z : ℂ | 0 < z.im} := by
  let F (n : ℕ) (z : ℂ) := T.read (actualComplexBandSymbol n (fun p => max p.1 0) z)
  have hLoc : TendstoLocallyUniformlyOn F (actualSemi T) atTop {z : ℂ | 0 < z.im} := by
    rw [tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    change 0<z.im at hz
    let b := z.im/2
    have hb : 0 < b := by dsimp [b]; linarith
    have hnb : {w : ℂ | b < w.im} ∈ 𝓝[{z : ℂ | 0 < z.im}] z :=
      mem_nhdsWithin_of_mem_nhds (Complex.continuous_im.continuousAt.eventually
        (lt_mem_nhds (show b<z.im by dsimp [b]; linarith)))
    refine ⟨_,hnb,?_⟩
    have ht : Tendsto (fun n : ℕ => Real.exp (-(b*(n:ℝ)))) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn w hw
    have hw' : 0 ≤ w.im := hb.le.trans (le_of_lt hw)
    rw [dist_eq_norm]
    refine ((actualSemi_tail T w hw' n (by positivity)).trans ?_).trans_lt hn
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hw.le (Nat.cast_nonneg (α:=ℝ) n)])
  exact hLoc.differentiableOn (Eventually.of_forall fun n => (actualTimeBand_entire T n (by positivity)).differentiableOn)
    (isOpen_lt continuous_const Complex.continuous_im)

omit [CompleteSpace H] in
theorem actualSemi_strongContinuous (v : H) :
    ContinuousOn (fun z : ℂ => actualSemi T z v) {z : ℂ | 0 ≤ z.im} := by
  let F (n : ℕ) (z : ℂ) := T.read (actualComplexBandSymbol n (fun p => max p.1 0) z) v
  have hU : TendstoUniformlyOn F (fun z => actualSemi T z v) atTop {z : ℂ | 0 ≤ z.im} := by
    rw [tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tendsto_iff_norm_sub_tendsto_zero.1 (T.cut_tendsto v)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
    change 0 ≤ z.im at hz
    rw [dist_eq_norm]
    change ‖actualSemi T z v-T.read (actualComplexBandSymbol n (fun p => max p.1 0) z) v‖<_
    rw [← actualSemi_cut T z hz n,ContinuousLinearMap.mul_apply,← map_sub]
    exact ((actualSemi T z).le_of_opNorm_le (actualSemi_norm T z hz) _).trans_lt (by rw [one_mul,norm_sub_rev];exact hn)
  exact hU.continuousOn (Eventually.of_forall fun n =>
    ((ContinuousLinearMap.apply ℂ H v).continuous.comp (actualTimeBand_entire T n (by positivity)).continuous).continuousOn)

omit [CompleteSpace H] in
theorem actualSemi_real (s : ℝ) : actualSemi T (s:ℂ)=T.U (s • coordinateAxis 0) := by
  unfold actualSemi JointSpectrum.U
  apply T.congr (actualSemiSymbol_bounded _ (by simp)) (translationWave_bounded _)
  intro p hp
  rw [actualSemiSymbol,axis_wave,component_zero,max_eq_left ((norm_nonneg _).trans hp)]
  unfold timePhase
  push_cast
  ring_nf
#print axioms XuGap.actualSemiSymbol_unit
#print axioms XuGap.actualSemiSymbol_bounded
#print axioms XuGap.actualSemi_norm
#print axioms XuGap.actualSemi_cut
#print axioms XuGap.actualSemi_tail
#print axioms XuGap.actualTimeBand_entire
#print axioms XuGap.actualSemi_holomorphic
#print axioms XuGap.actualSemi_strongContinuous
#print axioms XuGap.actualSemi_real
end XuGap
