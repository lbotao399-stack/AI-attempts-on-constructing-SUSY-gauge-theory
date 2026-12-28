import XuGap.NativeGridTranslation947
import XuGap.NativeGridPeriodicLp947
namespace XuGap.NativeGridTranslationBound947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947 XuGap.NativeGridShiftEnergy947
open XuGap.NativeGridIntegerShift947 XuGap.NativeGridTranslation947 XuGap.NativeGridPeriodicLp947
variable {E:Type*} [NormedAddCommGroup E]

theorem shiftSite_next (n:ℕ) (hn:0<n) (i:Fin 4) (k:ℕ) (j:Site n) :
    shiftSite n hn i k (nextSite n hn i j)=shiftSite n hn i (k+1) j := by
  funext r
  by_cases h:r=i
  · subst r
    apply Fin.ext
    simp only [shiftSite,nextSite,Function.update_self]
    rw [Nat.mod_add_mod,←Nat.add_assoc]
    congr 1
    omega
  · simp [shiftSite,nextSite,Function.update_of_ne h]

theorem shiftedIndex_integer_fraction (n:ℕ) (hn:0<n) (i:Fin 4) (k:ℕ)
    (t:ℝ) (ht:0≤t) (ht':t≤1/(n:ℝ)) (j:Site n) (x:Position) (hx:x∈gridCell n j) :
    periodicIndex n hn (shiftCoord i ((k:ℝ)/(n:ℝ)+t) x)=
      (by classical exact (if x∈crossingCell n i t j then shiftSite n hn i (k+1) j else shiftSite n hn i k j)) := by
  classical
  have he : shiftCoord i ((k:ℝ)/(n:ℝ)+t) x=
      shiftCoord i ((k:ℝ)/(n:ℝ)) (shiftCoord i t x) := by
    funext r
    by_cases hr:r=i
    · subst r
      simp [shiftCoord]; ring
    · simp [shiftCoord,Function.update_of_ne hr]
  rw [he,periodicIndex_grid_shift]
  split
  · rename_i h
    rw [shiftedIndex_cross n hn i t ht' j x hx h,shiftSite_next]
  · rename_i h
    rw [shiftedIndex_non_cross n hn i t ht j x hx h]

/-- For any positive signed coordinate translation s, the original
piecewise constant local interpolation has the actual discrete gradient
bound with physical h=1/n and harmless s+h. This is sufficient for the
mesoscopic smoothing scale and does not assume a continuum Sobolev
bound on a step function. -/
theorem periodic_step_translation_bound [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (n:ℕ) (hn:0<n) (i:Fin 4) (s:ℝ) (hs:0≤s) (v:Site n→E) :
    (∫ x,‖periodicStep n hn v (shiftCoord i s x)-periodicStep n hn v x‖^2 ∂unitMeasure)≤
      2*(s+1/(n:ℝ))^2*(1/(n:ℝ))^2*latticeEdgeEnergy n hn i v := by
  letI := unitMeasure_probability
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  let k := ⌊(n:ℝ)*s⌋.toNat
  have hnon : 0≤⌊(n:ℝ)*s⌋ := Int.floor_nonneg.mpr (mul_nonneg hn'.le hs)
  have hk : (k:ℝ)=(⌊(n:ℝ)*s⌋:ℤ) := by exact_mod_cast Int.toNat_of_nonneg hnon
  let t := s-(k:ℝ)/(n:ℝ)
  have hts : 0≤t := by
    unfold t
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hn').mpr (by rw [hk,mul_comm]; exact Int.floor_le _)
  have htt : t≤1/(n:ℝ) := by
    unfold t
    have h := Int.lt_floor_add_one ((n:ℝ)*s)
    have h' : s<((k:ℝ)+1)/(n:ℝ) := by
      apply (lt_div_iff₀ hn').mpr
      rw [hk,mul_comm]; exact h
    rw [add_div] at h'
    linarith only [h']
  let A (j:Site n) := ‖v (shiftSite n hn i k j)-v j‖^2+
        ‖v (shiftSite n hn i (k+1) j)-v j‖^2
  have hAE : ∀ᵐ x ∂unitMeasure,‖periodicStep n hn v (shiftCoord i s x)-periodicStep n hn v x‖^2≤
      ∑ j:Site n,(gridCell n j).indicator (fun _=>A j) x := by
    filter_upwards [ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico))] with x hx
    obtain ⟨j,hj⟩:=gridCell_cover n hn x hx
    rw [Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem hj]
      unfold periodicStep
      rw [periodicIndex_on_cell n hn j x hj]
      have hel : s=(k:ℝ)/(n:ℝ)+t := by unfold t; ring
      rw [hel,shiftedIndex_integer_fraction n hn i k t hts htt j x hj]
      unfold A
      split
      · exact le_add_of_nonneg_left (sq_nonneg _)
      · exact le_add_of_nonneg_right (sq_nonneg _)
    · intro r hr hrj
      exact Set.indicator_of_not_mem (fun hr'=>hrj (gridCell_unique n hn x r j hr' hj)) _
    · simp
  have heq : (∫ x,∑ j:Site n,(gridCell n j).indicator (fun _=>A j) x ∂unitMeasure)=
      (1/(n:ℝ))^4*∑ j:Site n,A j := by
    rw [integral_finset_sum _ (fun j _=>(integrable_const _).indicator (gridCell_measurable n j))]
    have hc (j:Site n) : (∫ x,(gridCell n j).indicator (fun _=>A j) x ∂unitMeasure)=(1/(n:ℝ))^4*A j := by
      rw [integral_indicator (gridCell_measurable n j),integral_const,smul_eq_mul]
      change ((unitMeasure.restrict (gridCell n j)) univ).toReal*_=_
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,gridCell_unit_measure n hn,
        ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
    simp_rw [hc]; rw [Finset.mul_sum]
  have hbound :
      (∫ x,‖periodicStep n hn v (shiftCoord i s x)-periodicStep n hn v x‖^2 ∂unitMeasure)≤
      (1/(n:ℝ))^4*∑ j:Site n,A j := by
    rw [←heq]
    have hI := ((periodicStep_shift_memLp n hn v i s 2).sub (periodicStep_memLp n hn v 2)).integrable_norm_pow (by norm_num)
    exact integral_mono_ae hI (integrable_finset_sum _ (fun j _=>(integrable_const _).indicator (gridCell_measurable n j))) hAE
  have hE := latticeEdgeEnergy_nonneg n hn i v
  have hsum : ∑ j:Site n,A j ≤2*((k:ℝ)+1)^2*latticeEdgeEnergy n hn i v := by
    unfold A
    rw [Finset.sum_add_distrib]
    have h1 := lattice_shift_energy n hn i v k
    have h2 := lattice_shift_energy n hn i v (k+1)
    push_cast at h2
    have h3 : (k:ℝ)^2≤((k:ℝ)+1)^2 := by gcongr; linarith
    have h4:=mul_le_mul_of_nonneg_right h3 hE
    nlinarith only [h1,h2,h4]
  have hK : ((k:ℝ)+1)/(n:ℝ)≤s+1/(n:ℝ) := by
    rw [add_div]
    unfold t at hts
    linarith only [hts]
  calc
    _≤(1/(n:ℝ))^4*(∑ j:Site n,A j):=hbound
    _≤(1/(n:ℝ))^4*(2*((k:ℝ)+1)^2*latticeEdgeEnergy n hn i v):=mul_le_mul_of_nonneg_left hsum (by positivity)
    _=2*(((k:ℝ)+1)/(n:ℝ))^2*(1/(n:ℝ))^2*latticeEdgeEnergy n hn i v := by ring
    _≤_:=by gcongr

end
end XuGap.NativeGridTranslationBound947
#print axioms XuGap.NativeGridTranslationBound947.shiftSite_next
#print axioms XuGap.NativeGridTranslationBound947.shiftedIndex_integer_fraction
#print axioms XuGap.NativeGridTranslationBound947.periodic_step_translation_bound
