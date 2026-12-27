import XuGap.LiftRecover

/-!
# The adjoint smear on the vacuum and its uniform high-energy tails
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : H →L[ℂ] H} {Ω : H} {Y : ℕ → H →L[ℂ] H} {m : ℕ} {C : ℝ}
variable (p : LiftCuts V Ω) (h : LiftGrowth V Y m C)

def shortSupport.dagger {f : TimeTest} {r : ℝ} (hf : shortSupport r f) : TimeTest :=
  compactTime (f := fun x => conj (f x))
    (Complex.conjCLE.contDiff.comp (f.smooth ⊤))
    (hf.compact.comp_left (g := conj) (map_zero _))

theorem shortSupport.dagger_support {f : TimeTest} {r : ℝ} (hf : shortSupport r f) :
    shortSupport r hf.dagger := by
  intro t ht
  change conj (f t) = 0
  rw [hf t ht,map_zero]

theorem LiftCuts.term_vacuum (h : LiftGrowth V Y m C) (f : TimeTest) (j : ℕ) :
    ‖(p.transfer h).part f j 0 Ω‖ ≤ (∫ t, ‖f t‖) * ‖Y j Ω‖ := by
  rw [p.term h,ContinuousLinearMap.integral_apply (p.integrable h f j)]
  exact convolution_L1 volume f f.integrable (p.vacuum_bound Y j)

theorem LiftCuts.column_vacuum (h : LiftGrowth V Y m C) (f : TimeTest) :
    p.column h f Ω = ∑' j, (p.transfer h).part f j 0 Ω :=
  (ContinuousLinearMap.apply ℂ H Ω).map_tsum ((p.transfer h).summable f 0)

def LiftCuts.daggerVacuum (h : LiftGrowth V Y m C) {f : TimeTest} {r : ℝ}
    (hf : shortSupport r f) := p.column (h.starred p.hermitian) hf.dagger Ω

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} {l : Filter ι} {V : ι → H →L[ℂ] H} {Ω : H} {Y : ι → ℕ → H →L[ℂ] H}
  {m : ℕ} {C : ℝ} (p : ∀ i, LiftCuts (V i) Ω) (h : ∀ i, LiftGrowth (V i) (Y i) m C)

theorem fixed_vacuum (f : TimeTest)
    (hv : ∀ j, Tendsto (fun i => ‖Y i j Ω‖) l (𝓝 0)) :
    Tendsto (fun i => (p i).column (h i) f Ω) l (𝓝 0) := by
  let A (i : ι) (j : ℕ) := ((p i).transfer (h i)).part f j 0 Ω
  have ht (j : ℕ) : Tendsto (fun i => A i j) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => (p i).term_vacuum (h i) f j) ?_
    simpa only [mul_zero] using (hv j).const_mul (∫ t, ‖f t‖)
  by_cases hn : Nonempty ι
  · obtain ⟨i₀⟩ := hn
    have k := lift_summable (liftCost_nonneg (h i₀).nonneg m f)
    have hb (i : ι) (j : ℕ) : ‖A i j‖ ≤ liftCost C m f * (1/(1+(j:ℝ))^2) * ‖Ω‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (((p i).transfer (h i)).bound f j 0) (norm_nonneg _))
    have ht' := tendsto_tsum_of_dominated_convergence (f := A)
      (g := fun _ => (0:H)) (k.mul_right ‖Ω‖) ht (Eventually.of_forall hb)
    simpa only [LiftCuts.column_vacuum,A,tsum_zero] using ht'
  · haveI : IsEmpty ι := not_nonempty_iff.mp hn
    exact tendsto_of_isEmpty

theorem adjoint_vacuum {r : ℝ} {f : TimeTest} (hf : shortSupport r f)
    (hv : ∀ j, Tendsto (fun i => ‖star (Y i j) Ω‖) l (𝓝 0)) :
    Tendsto (fun i => (p i).daggerVacuum (h i) hf) l (𝓝 0) :=
  fixed_vacuum p (fun i => (h i).starred (p i).hermitian) hf.dagger hv

end

#print axioms XuGap.shortSupport.dagger_support
#print axioms XuGap.LiftCuts.term_vacuum
#print axioms XuGap.LiftCuts.column_vacuum
#print axioms XuGap.fixed_vacuum
#print axioms XuGap.adjoint_vacuum

end XuGap
