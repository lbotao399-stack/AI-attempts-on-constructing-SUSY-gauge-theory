import XuGap.NativeGridCells947
namespace XuGap.NativeGridStep947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Genuine piecewise-constant native embedding on the exact disjoint
half-open lattice cells. No test-function smoothing is hidden here. -/
def step (n:ℕ) (v:Site n→E) (x:Position) : E :=
  ∑ j:Site n,(gridCell n j).indicator (fun _=>v j) x

omit [NormedSpace ℝ E] in
theorem step_on_cell (n:ℕ) (hn:0 < n) (v:Site n→E) (j:Site n) (x:Position) (hx:x∈gridCell n j) :
    step n v x=v j := by
  classical
  unfold step
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k hk hkj
    have hnot : x∉gridCell n k := by
      intro hk'
      exact hkj (gridCell_unique n hn x k j hk' hx)
    exact Set.indicator_of_not_mem hnot _
  · simp

omit [NormedSpace ℝ E] in
theorem step_integrable (n:ℕ) (v:Site n→E) : Integrable (step n v) unitMeasure := by
  letI := unitMeasure_probability
  unfold step
  exact integrable_finset_sum _ (fun j _=>(integrable_const _).indicator (gridCell_measurable n j))

omit [NormedSpace ℝ E] in
theorem step_memLp (n:ℕ) (v:Site n→E) (p:ℝ≥0∞) : MemLp (step n v) p unitMeasure := by
  letI := unitMeasure_probability
  unfold step
  exact memLp_finset_sum _ (fun j _=>(memLp_const _).indicator (gridCell_measurable n j))

theorem corner_mem_cell (n:ℕ) (hn:0 < n) (j:Site n) : corner n j∈gridCell n j := by
  rw [gridCell,mem_univ_pi]
  intro i
  exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩

omit [NormedSpace ℝ E] in
/-- The exact native step embedding is an isometry after the physical
n^-4 volume weight. This is an ordinary summed norm, not a fitted
normalization. -/
theorem step_norm_sq_integral (n:ℕ) (hn:0 < n) (v:Site n→E) :
    (∫ x,‖step n v x‖^2 ∂unitMeasure)=(1/(n:ℝ))^4*∑ j:Site n,‖v j‖^2 := by
  letI := unitMeasure_probability
  have he : ∀ᵐ x ∂unitMeasure,‖step n v x‖^2=
      ∑ j:Site n,(gridCell n j).indicator (fun _=>‖v j‖^2) x := by
    have ha : ∀ᵐ x ∂unitMeasure,x∈unitCell := ae_restrict_mem (MeasurableSet.pi
      (Set.to_countable _) (fun _ _=>measurableSet_Ico))
    filter_upwards [ha] with x hx
    obtain ⟨j,hj⟩:=gridCell_cover n hn x hx
    rw [step_on_cell n hn v j x hj,Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem hj]
    · intro k hk hkj
      exact Set.indicator_of_not_mem (fun hk'=>hkj (gridCell_unique n hn x k j hk' hj)) _
    · simp
  rw [integral_congr_ae he,integral_finset_sum _ (fun j _=>(integrable_const _).indicator (gridCell_measurable n j))]
  have hc (j:Site n) : (∫ x,(gridCell n j).indicator (fun _=>‖v j‖^2) x ∂unitMeasure)=
      (1/(n:ℝ))^4*‖v j‖^2 := by
    rw [integral_indicator (gridCell_measurable n j),integral_const,smul_eq_mul]
    change ((unitMeasure.restrict (gridCell n j)) Set.univ).toReal*‖v j‖^2=_
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,gridCell_unit_measure n hn,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hc]
  rw [Finset.mul_sum]

/-- Native sampling uses the actual n^-2 physical spin-field coordinate
factor. Consequently its unweighted finite ℓ² norm equals the volume
norm of the step interpolation. -/
def nativeSample (n:ℕ) (f:Position→E) (j:Site n) : E := (1/(n:ℝ)^2) • f (corner n j)

theorem native_sample_norm_eq (n:ℕ) (hn:0 < n) (f:Position→E) :
    (∑ j:Site n,‖nativeSample n f j‖^2)=
      ∫ x,‖step n (fun j=>f (corner n j)) x‖^2 ∂unitMeasure := by
  rw [step_norm_sq_integral n hn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold nativeSample
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  ring

omit [NormedSpace ℝ E] in
/-- Quantitative L² sampling error on the SAME cube from any actual
Lipschitz bound (which a smooth reference chart supplies). -/
theorem step_sampling_error (n:ℕ) (hn:0 < n) (f:Position→E) (hf:MemLp f 2 unitMeasure) (L:ℝ) (hL:0≤L)
    (hLip:∀ x∈unitCell,∀ y∈unitCell,‖f x-f y‖≤L*‖x-y‖) :
    (∫ x,‖f x-step n (fun j=>f (corner n j)) x‖^2 ∂unitMeasure)≤(L/(n:ℝ))^2 := by
  letI := unitMeasure_probability
  have ha : ∀ᵐ x ∂unitMeasure,x∈unitCell := ae_restrict_mem (MeasurableSet.pi
    (Set.to_countable _) (fun _ _=>measurableSet_Ico))
  have hb : ∀ᵐ x ∂unitMeasure,‖f x-step n (fun j=>f (corner n j)) x‖^2≤(L/(n:ℝ))^2 := by
    filter_upwards [ha] with x hx
    obtain ⟨j,hj⟩ := gridCell_cover n hn x hx
    rw [step_on_cell n hn _ j x hj]
    have hc := hLip x hx (corner n j) (gridCell_subset n hn j (corner_mem_cell n hn j))
    have hd := gridCell_corner_distance n hn j x hj
    have h := hc.trans (mul_le_mul_of_nonneg_left hd hL)
    rw [mul_one_div] at h
    gcongr
  have hi := (hf.sub (step_memLp n (fun j=>f (corner n j)) 2)).integrable_norm_pow (by norm_num)
  have h := integral_mono_ae hi (integrable_const ((L/(n:ℝ))^2)) hb
  simpa using h

/-- Exact integration of the actual grid step field with physical cell
mass n^-4, also for scalar overlap test functions. -/
theorem step_integral_eq [CompleteSpace E] (n:ℕ) (hn:0 < n) (v:Site n→E) :
    (∫ x,step n v x ∂unitMeasure)=(1/(n:ℝ))^4 • (∑ j:Site n,v j) := by
  letI := unitMeasure_probability
  unfold step
  rw [integral_finset_sum _ (fun j _=>(integrable_const _).indicator (gridCell_measurable n j))]
  have hc (j:Site n) : (∫ x,(gridCell n j).indicator (fun _=>v j) x ∂unitMeasure)=
      (1/(n:ℝ))^4 • v j := by
    rw [integral_indicator (gridCell_measurable n j),integral_const]
    change ((unitMeasure.restrict (gridCell n j)) Set.univ).toReal • v j=_
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,gridCell_unit_measure n hn,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hc]
  rw [Finset.smul_sum]

end
end XuGap.NativeGridStep947
#print axioms XuGap.NativeGridStep947.step_on_cell
#print axioms XuGap.NativeGridStep947.step_integrable
#print axioms XuGap.NativeGridStep947.step_memLp
#print axioms XuGap.NativeGridStep947.corner_mem_cell
#print axioms XuGap.NativeGridStep947.step_norm_sq_integral
#print axioms XuGap.NativeGridStep947.native_sample_norm_eq
#print axioms XuGap.NativeGridStep947.step_sampling_error

#print axioms XuGap.NativeGridStep947.step_integral_eq
