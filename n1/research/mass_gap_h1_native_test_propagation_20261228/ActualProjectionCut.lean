import XuGap.ActualProjectionBump
noncomputable section
open Filter Topology Metric
open scoped SchwartzMap ContDiff ENat
namespace XuGap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualUnitBump_diffBound (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y : E => ((actualUnitBump : ContDiffBump (0:E)) y : ℂ)-1) x‖≤C := by
  let g : E → ℂ := fun y => ↑((actualUnitBump : ContDiffBump (0:E)) y)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (actualUnitBump.contDiff (n:=⊤))
  have hc : HasCompactSupport g := actualUnitBump.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  by_cases hj : j=0
  · subst j
    refine ⟨2,by norm_num,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg actualUnitBump.nonneg,norm_one]
    linarith [actualUnitBump.le_one (x:=x)]
  · obtain ⟨C,hC⟩ := (hc.iteratedFDeriv (𝕜:=ℝ) j).norm.exists_bound_of_continuous
      ((hg.continuous_iteratedFDeriv (show (j : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).norm)
    refine ⟨|C|,abs_nonneg _,fun x => ?_⟩
    change ‖iteratedFDeriv ℝ j (fun y => g y-1) x‖≤_
    have h : iteratedFDeriv ℝ j (fun y => g y-1) x = iteratedFDeriv ℝ j g x := by
      ext a
      change iteratedFDeriv ℝ j (g + fun _ => (-1:ℂ)) x a = _
      rw [iteratedFDeriv_add_apply (hg.contDiffAt.of_le (by exact_mod_cast le_top)) (contDiffAt_const),
        iteratedFDeriv_const_of_ne hj]
      simp
    rw [h]
    exact (le_trans (by simpa using hC x) (le_abs_self _))

theorem actualProjectionBump_diffBound (P : Momentum →L[ℝ] E) (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ) x,
      ‖iteratedFDeriv ℝ j (fun y => actualProjectionBump P n y-1) x‖≤C := by
  obtain ⟨C,hC,h⟩ := actualUnitBump_diffBound (E:=E) j
  refine ⟨C,hC,fun n x => ?_⟩
  let g : E → ℂ := fun y => ↑((actualUnitBump : ContDiffBump (0:E)) y)-1
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp (actualUnitBump.contDiff (n:=⊤))).sub contDiff_const
  change ‖iteratedFDeriv ℝ j (g ∘ actualScaledProjection P n) x‖ ≤ C
  rw [(actualScaledProjection P n).iteratedFDeriv_comp_right hg x
    (show (j : WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (h _) (by positivity)).trans ?_
  apply mul_le_of_le_one_right hC
  apply pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _)
  exact (actualScaledProjection_norm P n).trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))

def actualProjectionCut (P : Momentum →L[ℝ] E) (n : ℕ) : 𝓢(Momentum,ℂ) →L[ℂ] 𝓢(Momentum,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (actualProjectionBump_temperate P n)

theorem actualProjectionCut_tendsto (P : Momentum →L[ℝ] E) (f : 𝓢(Momentum,ℂ)) :
    Tendsto (fun n => actualProjectionCut P n f) atTop (𝓝 f) :=
  actualSchwartz_multiplier_tendsto f (actualProjectionBump P) (actualProjectionBump_temperate P)
    (actualProjectionBump_diffBound P) (actualProjectionBump_plateau P)

theorem actualProjectionCut_support (P : Momentum →L[ℝ] E) (n : ℕ) (f : 𝓢(Momentum,ℂ)) :
    Function.support ⇑(actualProjectionCut P n f) ⊆
      Function.support ⇑f ∩ P ⁻¹' ball 0 (2*((n:ℝ)+1)*(1+‖P‖)) := by
  intro x hx
  constructor
  · intro hz
    apply hx
    change f x*actualProjectionBump P n x=0
    rw [hz,zero_mul]
  · apply actualProjectionBump_support P n
    intro hz
    apply hx
    change f x*actualProjectionBump P n x=0
    rw [hz,mul_zero]

#print axioms XuGap.actualUnitBump_diffBound
#print axioms XuGap.actualProjectionBump_diffBound
#print axioms XuGap.actualProjectionCut_tendsto
#print axioms XuGap.actualProjectionCut_support
end XuGap
