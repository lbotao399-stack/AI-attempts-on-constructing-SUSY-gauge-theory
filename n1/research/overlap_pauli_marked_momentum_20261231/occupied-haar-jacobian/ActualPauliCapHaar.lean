import ActualPauliHaarDensity

/-! Exact closed supported cap, the project cutoff delta=21/1000,
and true single-link normalized Haar measure in the Pauli chart.
The cap boundary is actually retained, not deleted by assumption. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Real MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
set_option maxHeartbeats 1000000

def sourceChordCap : Set Paper.SU2 := {g | Paper.size g≤21/1000}
def sourceLieCap : Set P3 := {x | pauliRadius x<Real.pi/2 ∧
    2*(1-Real.cos (pauliRadius x))≤(21/1000:ℝ)^2}

theorem sourceLieCap_measurable : MeasurableSet sourceLieCap := by
  apply lieOpenBall_measurable.inter
  exact measurableSet_le (continuous_const.mul
    (continuous_const.sub (Real.continuous_cos.comp pauliRadius_continuous))).measurable measurable_const

theorem sourceLieCap_subset : sourceLieCap⊆lieOpenBall := fun _ h=>h.1

theorem sourceChordCap_measurable : MeasurableSet sourceChordCap := by
  have hc : Continuous (fun g:Paper.SU2=>Paper.size g) :=
    (continuous_subtype_val.sub continuous_const).norm
  exact measurableSet_le hc.measurable measurable_const

theorem qMatrix_norm (q:E4) : ‖qMatrix q‖=‖q‖ := by
  have h := CStarRing.norm_star_mul_self (x:=star (qMatrix q))
  rw [star_star,qMatrix_mul_star,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_star] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [pow_two] using h.symm

def qOne : E4 := WithLp.toLp 2 ![1,0,0,0]

theorem qMatrix_one : qMatrix qOne=(1:Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMatrix,qOne]

theorem qMatrix_sub (q w:E4) : qMatrix (q-w)=qMatrix q-qMatrix w := by
  rw [sub_eq_add_neg,←neg_one_smul ℝ w,qMatrix_add,qMatrix_smul,neg_one_smul]
  rfl

theorem actual_SU2_chord_sq (g:Paper.SU2) : (Paper.size g)^2=2*(1-(qCoord g.val) 0) := by
  unfold Paper.size
  rw [←qMatrix_qCoord g,←qMatrix_one,←qMatrix_sub,qMatrix_norm,e4_norm_sq,qCoord_qMatrix]
  have h := e4_norm_sq (qCoord g.val)
  rw [qCoord_norm] at h
  change ((qCoord g.val) 0-1)^2+((qCoord g.val) 1-0)^2+
    ((qCoord g.val) 2-0)^2+((qCoord g.val) 3-0)^2=_
  nlinarith

/-- On the true hemisphere, the continuous Pauli coordinates
recover its scalar quaternion component as cos(|x|). -/
theorem physicalPauliLog_positive_spec (g:Paper.SU2) (hg:g∈positiveHemisphere) :
    physicalPauliLog g∈lieOpenBall ∧
      (qCoord g.val) 0=Real.cos (pauliRadius (physicalPauliLog g)) := by
  let b := physicalVectorPart g
  have hb : b∈bBall := hemi_tailSq_lt (su2ToSphere g) hg
  have hroot : hemiRoot b=(qCoord g.val) 0 := hemi_root_eq (su2ToSphere g) hg
  by_cases hz:pauliRadius b=0
  · have hb0 := (pauliRadius_zero_iff b).mp hz
    have hx : physicalPauliLog g=0 := by
      change radialInverse b=0
      rw [hb0]
      funext i
      simp [radialInverse]
    rw [hx,(pauliRadius_zero_iff (0:P3)).mpr rfl]
    have hsmall : (0:P3)∈lieOpenBall := by
      change pauliRadius (0:P3)<Real.pi/2
      rw [(pauliRadius_zero_iff (0:P3)).mpr rfl]
      linarith [Real.pi_pos]
    refine ⟨hsmall,?_⟩
    rw [←hroot,hb0]
    simp [hemiRoot,bSq]
  · have hbp : b∈vectorPunctured :=
      ⟨lt_of_le_of_ne (pauliRadius_nonneg b) (Ne.symm hz),hb⟩
    have h := radialInverse_in_range b hbp
    refine ⟨h.1.2,?_⟩
    change (qCoord g.val) 0=Real.cos (pauliRadius (radialInverse b))
    rw [←hroot,←hemiRoot_radialMap _ h.1,h.2]

theorem sourceChordCap_exact :
    sourceChordCap=positiveHemisphere∩physicalPauliLog ⁻¹' sourceLieCap := by
  ext g
  constructor
  · intro h
    have hs : Paper.size g<1 := (show Paper.size g≤21/1000 from h).trans_lt (by norm_num)
    have hp := (physicalPauliLog_principal g hs).1
    have hh := physicalPauliLog_positive_spec g hp
    refine ⟨hp,hh.1,?_⟩
    rw [←hh.2,←actual_SU2_chord_sq]
    have h0 := su2_size_nonneg g
    change Paper.size g≤21/1000 at h
    nlinarith
  · rintro ⟨hg,hc⟩
    have hh := physicalPauliLog_positive_spec g hg
    have hc2 : 2*(1-Real.cos (pauliRadius (physicalPauliLog g)))≤(21/1000:ℝ)^2 := hc.2
    rw [←hh.2,←actual_SU2_chord_sq] at hc2
    change Paper.size g≤21/1000
    nlinarith [su2_size_nonneg g]

/-- Exact single-link source cap Haar law, with no lost cap boundary
and the same actual Wilson-weighted relative chart as before. -/
theorem actual_SU2_supported_pauli_haar :
    Measure.map physicalPauliLog (Paper.haar.restrict sourceChordCap)=
      (volume.restrict sourceLieCap).withDensity pauliHaarDensity := by
  rw [sourceChordCap_exact,Set.inter_comm,
    ←Measure.restrict_restrict (physicalPauliLog_measurable sourceLieCap_measurable),
    ←Measure.restrict_map physicalPauliLog_measurable sourceLieCap_measurable,
    actual_SU2_pauli_haar_density,restrict_withDensity sourceLieCap_measurable,
    Measure.restrict_restrict sourceLieCap_measurable,Set.inter_eq_left.mpr sourceLieCap_subset]

end
end Step17Source.Occupied.HardTwo
