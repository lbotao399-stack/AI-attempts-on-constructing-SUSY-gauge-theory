import XuGap.NativeGridShift947
namespace XuGap.NativeGridShiftEnergy947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947
variable {E:Type*} [NormedAddCommGroup E]

theorem shiftedIndex_non_cross (n:ℕ) (hn:0 < n) (i:Fin 4) (s:ℝ) (hs:0≤s)
    (j:Site n) (x:Position) (hx:x∈gridCell n j) (hc:x∉crossingCell n i s j) :
    periodicIndex n hn (shiftCoord i s x)=j := by
  apply periodicIndex_on_cell n hn j
  rw [gridCell,mem_univ_pi]
  intro k
  have hk:=mem_univ_pi.mp hx k
  by_cases hki:k=i
  · subst k
    have hnot := (not_congr (crossingCell_mem n i s j x hx)).mp hc
    simp only [not_le] at hnot
    simp only [shiftCoord,Function.update_self,mem_Ico]
    exact ⟨by linarith [hk.1],by linarith⟩
  · simpa [shiftCoord,Function.update_of_ne hki] using hk

theorem shiftedIndex_cross (n:ℕ) (hn:0 < n) (i:Fin 4) (s:ℝ) (hs:s≤1/(n:ℝ))
    (j:Site n) (x:Position) (hx:x∈gridCell n j) (hc:x∈crossingCell n i s j) :
    periodicIndex n hn (shiftCoord i s x)=nextSite n hn i j := by
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  funext k
  by_cases hki:k=i
  · subst k
    have hk:=mem_univ_pi.mp hx i
    have hh:=(crossingCell_mem n i s j x hx).mp hc
    have hb : corner n j i+1/(n:ℝ)≤x i+s := by linarith
    have hu : x i+s<corner n j i+2/(n:ℝ) := by
      rw [show (2:ℝ)/(n:ℝ)=1/(n:ℝ)+1/(n:ℝ) by ring]
      exact (by linarith only [hk.2,hs] : x i+s<corner n j i+(1/(n:ℝ)+1/(n:ℝ)))
    have hfloor : ⌊(n:ℝ)*(x i+s)⌋ = ((j i).val:ℤ)+1 := by
      apply Int.floor_eq_iff.mpr
      unfold corner at hb hu
      rw [←add_div] at hb hu
      push_cast
      constructor
      · simpa [mul_comm] using (div_le_iff₀ hn').mp hb
      · have h := (lt_div_iff₀ hn').mp hu
        rw [mul_comm] at h
        linarith only [h]
    apply Fin.ext
    simp only [periodicIndex,shiftCoord,nextSite,Function.update_self]
    rw [hfloor]
    change (((((j i).val+1:ℕ):ℤ) % (n:ℤ))).toNat=((j i).val+1)%n
    rw [←Int.natCast_mod,Int.toNat_natCast]
  · have he := congrFun (periodicIndex_on_cell n hn j x hx) k
    simpa [periodicIndex,nextSite,shiftCoord,Function.update_of_ne hki] using he

/-- Exact cell translation energy for a fractional coordinate shift:
a proportion n*s of each original box crosses one adjacent native
site. Includes the real periodic wrap, not an omitted boundary seam.
For local smooth-bundle chart interpolation the input is compactly
supported in a chart and periodically extended. -/
theorem fractional_shift_energy (n:ℕ) (hn:0 < n) (i:Fin 4) (s:ℝ)
    (hs:0≤s) (hs':s≤1/(n:ℝ)) (v:Site n→E) :
    (∫ x,‖periodicStep n hn v (shiftCoord i s x)-periodicStep n hn v x‖^2 ∂unitMeasure)=
      s*(1/(n:ℝ))^3*∑ j:Site n,‖v (nextSite n hn i j)-v j‖^2 := by
  letI := unitMeasure_probability
  have hm (j:Site n) : MeasurableSet (crossingCell n i s j):=MeasurableSet.pi
    (Set.to_countable _) (fun _ _=>measurableSet_Ico)
  have hAE : ∀ᵐ x ∂unitMeasure,‖periodicStep n hn v (shiftCoord i s x)-periodicStep n hn v x‖^2=
      ∑ j:Site n,(crossingCell n i s j).indicator (fun _=>‖v (nextSite n hn i j)-v j‖^2) x := by
    filter_upwards [ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico))] with x hx
    obtain ⟨j,hj⟩:=gridCell_cover n hn x hx
    rw [Finset.sum_eq_single j]
    · unfold periodicStep
      rw [periodicIndex_on_cell n hn j x hj]
      by_cases h:x∈crossingCell n i s j
      · rw [shiftedIndex_cross n hn i s hs' j x hj h,Set.indicator_of_mem h]
      · rw [shiftedIndex_non_cross n hn i s hs j x hj h,Set.indicator_of_not_mem h,sub_self,norm_zero]
        norm_num
    · intro k hk hkj
      apply Set.indicator_of_not_mem
      intro hk'
      exact hkj (gridCell_unique n hn x k j (crossingCell_subset n i s hs' k hk') hj)
    · simp
  rw [integral_congr_ae hAE,integral_finset_sum _ (fun j _=>(integrable_const _).indicator (hm j))]
  have hval (j:Site n) :
      (∫ x,(crossingCell n i s j).indicator (fun _=>‖v (nextSite n hn i j)-v j‖^2) x ∂unitMeasure)=
        s*(1/(n:ℝ))^3*‖v (nextSite n hn i j)-v j‖^2 := by
    rw [integral_indicator (hm j),integral_const,smul_eq_mul]
    change ((unitMeasure.restrict (crossingCell n i s j)) univ).toReal*_=_
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,crossingCell_measure n hn i s hs hs',
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hval]
  rw [Finset.mul_sum]

end
end XuGap.NativeGridShiftEnergy947
#print axioms XuGap.NativeGridShiftEnergy947.shiftedIndex_non_cross
#print axioms XuGap.NativeGridShiftEnergy947.shiftedIndex_cross
#print axioms XuGap.NativeGridShiftEnergy947.fractional_shift_energy
