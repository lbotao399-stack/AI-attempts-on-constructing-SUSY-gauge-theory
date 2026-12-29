import XuGap.ActualUnitIntervalGroup
import XuGap.ActualDilatedShell
import XuGap.ActualWindowWave
import XuGap.ActualPointTimeBlocks
import XuGap.ActualCoordinateProjection
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualTimeAxis_eq_axis : actualTimeAxis = axis 0 := rfl
omit [CompleteSpace H] in
theorem actualAdjacentBands (j:ℕ) :
    S.resolution.band j + S.resolution.band (j+1) =
      S.cut ((j:ℝ)+2) - (if j=0 then 0 else S.cut j) := by
  have h:=S.slice_sum (j+2) (by omega)
  rw [Finset.sum_range_succ,Finset.sum_range_succ] at h
  change (∑ k ∈ Finset.range j,S.resolution.band k)+S.resolution.band j+
    S.resolution.band (j+1)=_ at h
  push_cast at h
  by_cases hz:j=0
  · subst j
    simpa using h
  · rw [if_neg hz]
    rw [show (∑ k ∈ Finset.range j,S.resolution.band k)=S.cut j from S.slice_sum j (Nat.pos_of_ne_zero hz)] at h
    exact eq_sub_iff_add_eq.mpr (by rw [←h]; abel)
omit [CompleteSpace H] in
theorem actualWindowWave_adjacent (e:ℝ) (he:0<e) (j:ℕ) (t:ℝ)
    (g:∀ k:ℕ,BandGrid (k+1:ℝ)) :
    actualWindowWave S e j (t • axis 0) =
      (actualIntervalGroupFromSpectrum (actualDilatedSpectrum S e⁻¹ (inv_pos.mpr he)) j (g j)).actual t +
      (actualIntervalGroupFromSpectrum (actualDilatedSpectrum S e⁻¹ (inv_pos.mpr he)) (j+1) (g (j+1))).actual t := by
  let T:=actualDilatedSpectrum S e⁻¹ (inv_pos.mpr he)
  rw [actualIntervalGroup_actual,actualIntervalGroup_actual,←mul_add,actualAdjacentBands]
  change S.move (e⁻¹ • (t • axis 0))*actualEnergyWindow S e j =
    T.move (t • axis 0)*(T.cut ((j:ℝ)+2)-(if j=0 then 0 else T.cut j))
  rw [actualDilatedSpectrum_move,actualEnergyWindow_eq S e he.le j]
  simp only [T,actualDilatedSpectrum_cut,div_inv_eq_mul]
  simp only [mul_comm e]
theorem actualPaddedWindowTimeZero (e:ℝ) (he:0<e) (j k:ℕ) (D:H→L[ℂ]H) (u:TimeTest)
    (h:∀ x ∈ Icc (j:ℝ) (j+2),∀ y ∈ Icc (k:ℝ) (k+2),timeFreq u (x-y)=0):
    (∫ t:ℝ,u t • (actualWindowWave S e j (t • axis 0)*D*actualWindowWave S e k ((-t) • axis 0)))=0:=by
  let T:=actualDilatedSpectrum S e⁻¹ (inv_pos.mpr he)
  let g (k:ℕ):BandGrid (k+1:ℝ):=Classical.choice (band_grid (by positivity:0≤(k:ℝ)+1))
  let A (l:ℕ):IntervalGroup H l:=actualIntervalGroupFromSpectrum T l (g l)
  have hc (i:ℕ): (∀ t, ‖(A i).actual t‖≤1) := by
    intro t
    exact le_of_tendsto ((A i).realize t).norm (Eventually.of_forall fun n=>(A i).contract n t)
  have hi (i m:ℕ): Integrable (fun t:ℝ=>u t • ((A i).actual t * D * (A m).actual (-t))) := by
    have hv (l:ℕ):Continuous ((A l).actual):=by
      have eq (t:ℝ):(A l).actual t=actualWindowWave T (1/2) (2*l) (((1/2:ℝ)*t) • axis 0):=by
        change (actualIntervalGroupFromSpectrum T l (g l)).actual t=_
        have hw:actualEnergyWindow T (1/2) (2*l)=T.resolution.band l:=
          ActualUltraPreHilbert.actualEvenWindow_half_resolution T l
        rw [actualIntervalGroup_actual,actualWindowWave,hw,smul_smul]
        congr 2
        ring_nf
      rw [show (A l).actual = fun t:ℝ=>actualWindowWave T (1/2) (2*l) (((1/2:ℝ)*t) • axis 0) from funext eq]
      exact (actualWindowWave_cont T (1/2) (by norm_num) (2*l)).comp
        ((continuous_const.mul continuous_id).smul continuous_const)
    exact u.integrable.norm.mul_const ‖D‖ |>.mono' 
      (u.continuous.smul (((hv i).mul continuous_const).mul ((hv m).comp continuous_neg))).aestronglyMeasurable
      (Eventually.of_forall fun t=>by
        refine (norm_smul (u t) ((A i).actual t * D * (A m).actual (-t))).trans_le ?_
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hc m (-t))).trans
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc i t)))))
  have hz (i m:ℕ) (hij : j ≤ i) (hij' : i ≤ j+1) (hkm : k ≤ m) (hkm' : m ≤ k+1):
      (∫ t:ℝ,u t • ((A i).actual t * D * (A m).actual (-t)))=0:=
    (A i).integral_zero (A m) D u (fun x hx y hy=>h x ⟨(Nat.cast_le.mpr hij).trans hx.1,
        by
          have h' : (i:ℝ)≤(j:ℝ)+1 := by exact_mod_cast hij'
          linarith [hx.2]⟩ y
      ⟨(Nat.cast_le.mpr hkm).trans hy.1,by
        have h' : (m:ℝ)≤(k:ℝ)+1 := by exact_mod_cast hkm'
        linarith [hy.2]⟩)
  have hw1 (t:ℝ):actualWindowWave S e j (t • axis 0)=
      (A j).actual t+(A (j+1)).actual t:=actualWindowWave_adjacent S e he j t g
  have hw2 (t:ℝ):actualWindowWave S e k ((-t) • axis 0)=
      (A k).actual (-t)+(A (k+1)).actual (-t):=actualWindowWave_adjacent S e he k (-t) g
  simp_rw [hw1,hw2]
  change (∫ t:ℝ,u t • (((A j).actual t+(A (j+1)).actual t)*D*
    ((A k).actual (-t)+(A (k+1)).actual (-t))))=0
  simp_rw [add_mul,mul_add,smul_add]
  let M (i m:ℕ) (t:ℝ):H→L[ℂ]H:=u t • ((A i).actual t * D * (A m).actual (-t))
  change (∫ t:ℝ,(M j k t+M j (k+1) t)+(M (j+1) k t+M (j+1) (k+1) t))=0
  have hM (i m:ℕ):Integrable (M i m):=hi i m
  have h₀ : (∫ t:ℝ,(M j k t+M j (k+1) t)+(M (j+1) k t+M (j+1) (k+1) t)) =
      (∫ t:ℝ,M j k t+M j (k+1) t)+(∫ t:ℝ,M (j+1) k t+M (j+1) (k+1) t) :=
    integral_add ((hM j k).add (hM j (k+1))) ((hM (j+1) k).add (hM (j+1) (k+1)))
  have h₁ : (∫ t:ℝ,M j k t+M j (k+1) t) =
      (∫ t:ℝ,M j k t)+(∫ t:ℝ,M j (k+1) t) :=
    integral_add (hM j k) (hM j (k+1))
  have h₂ : (∫ t:ℝ,M (j+1) k t+M (j+1) (k+1) t) =
      (∫ t:ℝ,M (j+1) k t)+(∫ t:ℝ,M (j+1) (k+1) t) :=
    integral_add (hM (j+1) k) (hM (j+1) (k+1))
  have hZ (i m:ℕ) (hij : j ≤ i) (hij' : i ≤ j+1) (hkm : k ≤ m) (hkm' : m ≤ k+1):
      (∫ t:ℝ,M i m t)=0 := hz i m hij hij' hkm hkm'
  calc
    _ = _ := h₀
    _ = ((∫ t:ℝ,M j k t)+(∫ t:ℝ,M j (k+1) t))+
        ((∫ t:ℝ,M (j+1) k t)+(∫ t:ℝ,M (j+1) (k+1) t)) :=
      congrArg₂ (·+·) h₁ h₂
    _ = 0 := by
      rw [hZ j k le_rfl (by omega) le_rfl (by omega),hZ j (k+1) le_rfl (by omega) (by omega) le_rfl,
        hZ (j+1) k (by omega) le_rfl le_rfl (by omega),hZ (j+1) (k+1) (by omega) le_rfl (by omega) le_rfl]
      abel
#print axioms XuGap.actualTimeAxis_eq_axis
#print axioms XuGap.actualAdjacentBands
#print axioms XuGap.actualWindowWave_adjacent
#print axioms XuGap.actualPaddedWindowTimeZero
end XuGap
