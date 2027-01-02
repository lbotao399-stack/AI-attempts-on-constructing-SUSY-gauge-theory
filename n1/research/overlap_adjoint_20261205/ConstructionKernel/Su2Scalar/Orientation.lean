import Su2Scalar.Segment

/-! The actual plus-exponent Pfaffian is strictly positive on every admitted component, including configurations with massless physical zero modes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU1SourceWellDefinedU01

theorem pf_continuous (n : ℕ) [NeZero n] : Continuous (pf (n:=n)) := by
  have hh : Continuous (fun A : Op n => charge * A) := continuous_const.mul continuous_id
  apply orderedWord_continuous (slotCount n) 0
    (fun A => orderedMatrix (charge * A)) (fun _ j => Fin.elim0 j) _ continuous_const
  apply continuous_matrix
  intro i j
  exact (continuous_apply _).comp ((continuous_apply _).comp hh)

theorem segment_continuous (A : Op n) : Continuous (segment A) := by
  unfold segment
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
    continuous_const).add (Complex.continuous_ofReal.smul continuous_const)

variable [NeZero n]

theorem pf_one (e : Even n) : pf (1:Op n) = 1 := by
  rw [pf,mul_one,charge_orientation e]

theorem pf_squared (e : Even n) {A : Op n} (h : (charge*A)ᵀ = -(charge*A)) :
    pf A ^ 2 = A.det := by
  rw [pf,pfaffian_square _ (slot_even _) (skew_ordered h),order_det,Matrix.det_mul,
    charge_det_one e,one_mul]

variable {β : ℝ} {U : Config (n*3)} {m : ℝ}

theorem segment_real (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m s : ℝ) :
    conj (pf (segment (lifted U m) s)) = pf (segment (lifted U m) s) := by
  obtain ⟨r,hr⟩ := slot_even (n*3)
  exact calibrated_real _ _ _ (show 2*r = slotCount (n*3) by omega)
    (ordered_reality _ (segment_fixed h m s)) _ (ordered_reality _ (charge_fixed h))
    (charge_orientation (e.mul_right _))

theorem segment_ne (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    pf (segment (lifted U m) s) ≠ 0 := by
  intro he
  have hd := pf_squared (e.mul_right _) (segment_skew h m s)
  rw [he,zero_pow (by norm_num)] at hd
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (segment_unit h hm hs)).ne_zero hd.symm

theorem segment_positive (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < (pf (segment (lifted U m) s)).re := by
  let f := fun t => (pf (segment (lifted U m) t)).re
  have hf : Continuous f := Complex.continuous_re.comp
    ((pf_continuous _).comp (segment_continuous _))
  by_contra! hn
  have hz : (0:ℝ) ∈ Set.uIcc (f s) (f 0) :=
    Set.mem_uIcc_of_le hn (by simp [f,start,pf_one (e.mul_right 3)])
  obtain ⟨t,ht,htz⟩ := intermediate_value_uIcc hf.continuousOn hz
  apply segment_ne e h hm (s:=t) (by
    rw [Set.uIcc_of_ge hs.1] at ht
    exact ⟨ht.1,ht.2.trans hs.2⟩)
  rw [← Complex.conj_eq_iff_re.mp (segment_real e h m t)]
  change (f t:ℂ) = 0
  rw [htz,Complex.ofReal_zero]

theorem positive (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    0 < (pf (lifted U m)).re ∧ ((pf (lifted U m)).re:ℂ) = pf (lifted U m) ∧
    pf (lifted U m)^2 = (lifted U m).det := by
  have hr := segment_real e h m 1
  have hp := segment_positive e h hm (s:=1) ⟨zero_le_one,le_rfl⟩
  rw [finish] at hr hp
  exact ⟨hp,Complex.conj_eq_iff_re.mp hr,pf_squared (e.mul_right _) (full_skew h m)⟩

end XuGap.Su2Construction.Scalar
end
