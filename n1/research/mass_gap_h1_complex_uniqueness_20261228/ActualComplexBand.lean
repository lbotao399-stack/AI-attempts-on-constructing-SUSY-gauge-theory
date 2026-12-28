import XuGap.BandSlope
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap
theorem actualComplexDerivative_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℂ → V} {a : V} {M : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℂ), ‖f t-f 0-t • a‖≤‖t‖^2*M) :
    HasDerivAt f a 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℂ => ‖t‖*M) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id.norm.tendsto (0:ℂ)).mul_const M).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht' ht0
  have he : t ≠ 0 := ht0
  rw [zero_add,← inv_smul_smul₀ he a,← smul_sub,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr he)]
  exact ht'.trans_eq (by ring)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H)
def actualComplexBandSymbol (E : ℝ) (a : FourMomentum → ℝ) (z : ℂ) : FourMomentum → ℂ :=
  fun p => Complex.exp (Complex.I*z*(a p:ℂ))*energySymbol E p

theorem actualComplexBandSymbol_bounded (E : ℝ) (a : FourMomentum → ℝ) (M : ℝ)
    (hm : Measurable a) (hM : ∀ p, p.1≤E → ‖a p‖≤M) (_hM0 : 0 ≤ M) (z : ℂ) :
    BoundedSymbol (actualComplexBandSymbol E a z) := by
  refine ⟨?_,Real.exp (‖z‖*M),?_⟩
  · exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp hm))).mul (energySymbol_bounded E).1
  · intro p
    by_cases h : p.1≤E
    · rw [actualComplexBandSymbol,energySymbol,if_pos h,mul_one,Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        (Complex.I*z*(a p:ℂ)).re ≤ ‖Complex.I*z*(a p:ℂ)‖ := Complex.re_le_norm _
        _ ≤ ‖z‖*M := by
          rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hM p h) (norm_nonneg _)
    · simp [actualComplexBandSymbol,energySymbol,h,Real.exp_nonneg]
#print axioms XuGap.actualComplexDerivative_quadratic
#print axioms XuGap.actualComplexBandSymbol_bounded

def actualComplexBandRate (E : ℝ) (a : FourMomentum → ℝ) (p : FourMomentum) :=
  Complex.I*(a p:ℂ)*energySymbol E p
theorem actualComplexBandRate_bounded (E : ℝ) (a : FourMomentum → ℝ) (M : ℝ)
    (hm : Measurable a) (hM : ∀ p, p.1≤E → ‖a p‖≤M) (hM0 : 0 ≤ M) :
    BoundedSymbol (actualComplexBandRate E a) := by
  refine ⟨(measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm)).mul
      (energySymbol_bounded E).1,M,?_⟩
  intro p
  by_cases h : p.1≤E
  · simpa [actualComplexBandRate,energySymbol,h,norm_mul,Complex.norm_I,Complex.norm_real] using hM p h
  · simpa [actualComplexBandRate,energySymbol,h] using hM0

theorem actualComplexBand_entire (E : ℝ) (a : FourMomentum → ℝ) (M : ℝ)
    (hm : Measurable a) (hM : ∀ p, p.1≤E → ‖a p‖≤M) (hM0 : 0 ≤ M) :
    Differentiable ℂ (fun z : ℂ => T.read (actualComplexBandSymbol E a z)) := by
  intro z
  let b (z : ℂ) := actualComplexBandSymbol E a z
  let k := actualComplexBandRate E a
  have hb := actualComplexBandSymbol_bounded E a M hm hM hM0
  have hk := actualComplexBandRate_bounded E a M hm hM hM0
  let D := fun p => k p*b z p
  have hd : BoundedSymbol D := hk.product (hb z)
  have hh : HasDerivAt (fun u : ℂ => T.read (b (z+u))) (T.read D) 0 := by
    apply actualComplexDerivative_quadratic (M:=Real.exp (‖z‖*M)*M^2)
    have hcont : Continuous (fun u : ℂ => ‖u‖*M) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖*M<1))] with u hu
    rw [add_zero,← T.scale u hd,← T.sub (hb (z+u)) (hb z),
      ← T.sub ((hb (z+u)).diff (hb z)) (hd.scale u)]
    apply T.cost (((hb (z+u)).diff (hb z)).diff (hd.scale u))
    intro p
    by_cases hp : p.1≤E
    · have hB : ‖Complex.I*u*(a p:ℂ)‖≤‖u‖*M := by
        rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _)
      have hbase : ‖b z p‖ ≤ Real.exp (‖z‖*M) := by
        dsimp [b,actualComplexBandSymbol]
        rw [energySymbol,if_pos hp,mul_one,Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        exact (Complex.re_le_norm _).trans (by
          rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _))
      -- exact exponential factorization, including the literal energy mask
      change ‖b (z+u) p-b z p-u*(k p*b z p)‖≤_
      rw [show b (z+u) p-b z p-u*(k p*b z p) =
        b z p*(Complex.exp (Complex.I*u*(a p:ℂ))-1-Complex.I*u*(a p:ℂ)) by
          dsimp [b,k,actualComplexBandSymbol,actualComplexBandRate]
          rw [energySymbol,if_pos hp,mul_one,mul_one,
            show Complex.I*(z+u)*(a p:ℂ)=Complex.I*z*(a p:ℂ)+Complex.I*u*(a p:ℂ) by ring,
            Complex.exp_add]
          ring]
      rw [norm_mul]
      refine (mul_le_mul (by
        change ‖actualComplexBandSymbol E a z p‖ ≤ _
        exact hbase)
        ((Complex.norm_exp_sub_one_sub_id_le (hB.trans hu.le)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hB 2)) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
    · simp [b,k,D,actualComplexBandSymbol,actualComplexBandRate,energySymbol,hp]
      positivity
  have hh' : HasDerivAt (fun u : ℂ => T.read (b (z+u))) (T.read D) (z-z) := by simpa using hh
  have hshift := hh'.comp_sub_const z z
  refine hshift.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  change T.read (b u)=T.read (b (z+(u-z)))
  rw [show z+(u-z)=u by ring]
#print axioms XuGap.actualComplexBandRate_bounded
#print axioms XuGap.actualComplexBand_entire
end XuGap
