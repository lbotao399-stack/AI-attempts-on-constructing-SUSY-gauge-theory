import XuGap.NativeGridTaylorEnergy947
namespace XuGap.NativeSmoothStencilEnergy947
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridShift947 XuGap.NativeGridCells947 XuGap.NativeGridMollifier947 XuGap.NativeGridTaylorEnergy947

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option linter.unusedSectionVars false

def taylorRem (f:Position→E) (a:Position) (x:Position):E :=
  f (x+a)-f x-fderiv ℝ f x a

theorem taylorRem_zero (f:Position→E) (x:Position):taylorRem f 0 x=0:=by simp [taylorRem]

theorem finite_weighted_CS {I:Type*} (S:Finset I) (a b:I→ℝ) (ha:∀ i∈S,0≤a i) :
    (∑ i∈S,a i*b i)^2≤(∑ i∈S,a i)*(∑ i∈S,a i*(b i)^2):=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq S (fun i=>Real.sqrt (a i)) (fun i=>Real.sqrt (a i)*b i)
  have h1 (i:I) (hi:i∈S):Real.sqrt (a i)*(Real.sqrt (a i)*b i)=a i*b i:=by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (ha i hi)]
  rw [Finset.sum_congr rfl h1] at h
  rw [Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (ha i hi))] at h
  have h2 (i:I) (hi:i∈S):(Real.sqrt (a i)*b i)^2=a i*(b i)^2:=by rw [mul_pow,Real.sq_sqrt (ha i hi)]
  rwa [Finset.sum_congr rfl h2] at h

/-- Full finite genuine flat stencil Taylor bound, retaining the
physical second moment with its actual kernel coefficients. No
cardinality loss in the number of loop displacements. -/
theorem finite_stencil_L2_taylor {I:Type*} (S:Finset I)
    (K:I→E→L[ℝ]E) (a:I→Position) (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    let f:=smoothStep n hn v ell he
    (∫ x,‖∑ i∈S,K i (taylorRem f (a i) x)‖^2∂unitMeasure) ≤
      (∑ i∈S,‖K i‖*‖a i‖^2)^2*
      ((ell⁻¹^2*(∫ w,‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) w‖))^2*
        ∫ x,‖periodicStep n hn v x‖^2∂unitMeasure) := by
  letI := unitMeasure_probability
  let f:=smoothStep n hn v ell he
  let b (i:I):ℝ:=‖K i‖*‖a i‖^2
  let H:ℝ:=(ell⁻¹^2*(∫ w,‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) w‖))^2*
        ∫ x,‖periodicStep n hn v x‖^2∂unitMeasure
  let R (i:I) (x:Position):ℝ:=‖taylorRem f (a i) x‖/(‖a i‖^2)
  have hb (i:I):0≤b i:=by positivity
  have hR0 (i:I):∀ x,0≤R i x:=fun _=>by unfold R; positivity
  have hpt (i:I) (x:Position): ‖K i (taylorRem f (a i) x)‖≤ b i*R i x:=by
    by_cases h:a i=0
    · simp [h,taylorRem_zero,b,R]
    · have hnz:‖a i‖≠0:=norm_ne_zero_iff.mpr h
      apply ((K i).le_opNorm _).trans_eq
      unfold b R
      field_simp [hnz]
      ring
  have hpoint (x:Position):‖∑ i∈S,K i (taylorRem f (a i) x)‖^2≤
      (∑ i∈S,b i)*(∑ i∈S,b i*(R i x)^2):=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i _=>hpt i x))) 2).trans (finite_weighted_CS S b (fun i=>R i x) (fun i _=>hb i))
  have hH:0≤H:=by positivity
  have hRE (i:I):(∫ x,(R i x)^2 ∂unitMeasure)≤H:=by
    by_cases h:a i=0
    · simpa [R,h,taylorRem_zero] using hH
    · have hnz:‖a i‖≠0:=norm_ne_zero_iff.mpr h
      have hp:0<‖a i‖^4:=by positivity
      have ht:=smoothStep_taylor_L2 n hn v ell he (a i)
      dsimp only at ht
      rw [mul_assoc] at ht
      change (∫ x,‖taylorRem f (a i) x‖^2∂unitMeasure)≤‖a i‖^4*H at ht
      unfold R
      simp_rw [div_pow,←pow_mul]
      change (∫ x,‖taylorRem f (a i) x‖^2/‖a i‖^4∂unitMeasure)≤H
      rw [integral_div]
      exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using ht)
  have hRcont (i:I):Continuous (R i):=by
    unfold R taylorRem f
    have hc:=smoothStep_contDiff n hn v ell he
    exact (((hc.continuous.comp (continuous_id.add continuous_const)).sub hc.continuous).sub
      (((hc.fderiv_right (by norm_num : 0+1≤(2:WithTop ℕ∞))).continuous).clm_apply continuous_const)).norm.div_const _
  -- Continuous periodic rows on the compact closure of the physical
  -- unit cell, restricted to the actual native measure.
  have hIc (g:Position→ℝ) (hg:Continuous g): Integrable g unitMeasure:=by
    let C: Set Position:=Set.univ.pi (fun _:Fin 4=>Set.Icc (0:ℝ) 1)
    have hCcompact:IsCompact C:=isCompact_univ_pi (fun _=>isCompact_Icc)
    have hsubset:unitCell⊆C:=by
      intro x hx
      rw [unitCell,Set.mem_univ_pi] at hx
      unfold C
      rw [Set.mem_univ_pi]
      exact fun i=>⟨(hx i).1,(hx i).2.le⟩
    exact (hg.continuousOn.integrableOn_compact hCcompact).mono_set hsubset
  have hRI (i:I):Integrable (fun x=>b i*(R i x)^2) unitMeasure:=
    hIc _ (continuous_const.mul ((hRcont i).pow 2))
  have hIS : Integrable (fun x=>(∑ i∈S,b i)*(∑ i∈S,b i*(R i x)^2)) unitMeasure:=
    (integrable_finset_sum _ (fun i _=>hRI i)).const_mul _
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) hIS
    (Filter.Eventually.of_forall hpoint)).trans
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>hRI i)]
  simp_rw [integral_const_mul]
  have hh:(∑ i∈S,b i*(∫ x,(R i x)^2∂unitMeasure))≤∑ i∈S,b i*H :=
    Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hRE i) (hb i))
  apply (mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg (fun i _=>hb i))).trans_eq
  change _=(∑ i∈S,b i)^2*H
  rw [←Finset.sum_mul]
  ring

end
end XuGap.NativeSmoothStencilEnergy947
#print axioms XuGap.NativeSmoothStencilEnergy947.taylorRem_zero
#print axioms XuGap.NativeSmoothStencilEnergy947.finite_weighted_CS
#print axioms XuGap.NativeSmoothStencilEnergy947.finite_stencil_L2_taylor
