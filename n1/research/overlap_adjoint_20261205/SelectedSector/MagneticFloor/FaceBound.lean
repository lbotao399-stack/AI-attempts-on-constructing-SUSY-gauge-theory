import SelectedSector.FaceFactor

/-! Bound the mixed contraction before the uniform limit.
This applies even if the half-amplitude vanishes after integration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {h : Y → ℂ} {A B : Y → X}

theorem face_finite {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    2 * ‖∑ i, conj (u i) * v i‖ ≤
      (∑ i, conj (u i) * u i).re + (∑ i, conj (v i) * v i).re := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Complex.re_sum,Complex.re_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_conj,← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  linarith only [sq_nonneg (‖u i‖ - ‖v i‖)]

theorem face_mixed (hi : Integrable h μ) (ha : Measurable A) (hb : Measurable B)
    {f : C(X × X, ℝ)} (hf : f ∈ closure (faceSquares X)) :
    2 * ‖facePairing μ h A B f‖ ≤
      (facePairing μ h A A f).re + (facePairing μ h B B f).re := by
  have c := isClosed_le
    ((continuous_const (y := (2:ℝ))).mul (face_pairing_continuous hi ha hb).norm)
    ((Complex.continuous_re.comp (face_pairing_continuous hi ha ha)).add
      (Complex.continuous_re.comp (face_pairing_continuous hi hb hb)))
  refine closure_minimal (fun g hg => ?_) c hf
  obtain ⟨ι,i,v,hv⟩ := hg
  change 2 * ‖facePairing μ h A B g‖ ≤
    (facePairing μ h A A g).re + (facePairing μ h B B g).re
  rw [face_factor v hv hi ha hb,face_factor v hv hi ha ha,face_factor v hv hi hb hb]
  exact face_finite _ _

#print axioms XuGap.SelectedSector.face_finite
#print axioms XuGap.SelectedSector.face_mixed
end XuGap.SelectedSector
