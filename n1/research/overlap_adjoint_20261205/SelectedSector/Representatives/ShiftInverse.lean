import SelectedSector.FitDrift

/-! Vacuum energy (15) and the finite-cutoff shift in Lemma 5.
The shift is a consequence of the response, not a new free choice. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
variable {n : ℕ} (P : OriginalFit n)

theorem displacement_inverse_bound (s : Fin (n+1)) {x y : ℝ}
    (hx : |x| ≤ P.r 0/8) (hy : |y| ≤ P.r 0/8) :
    |y-x-(displacementAt P s y - displacementAt P s x)| ≤
      |displacementAt P s y - displacementAt P s x|/398 := by
  have h := displacement_control P s hx hy
  rw [abs_sub_comm] at h
  have e := abs_add_le (y-x-(displacementAt P s y - displacementAt P s x))
    (displacementAt P s y - displacementAt P s x)
  rw [sub_add_cancel] at e
  linarith only [h,e]

theorem displacement_inverse (s : Fin (n+1)) {δ C : ℝ} (hc : 0 ≤ C)
    (room : ∀ t ∈ Icc (δ-C) δ, |t| ≤ P.r 0/8)
    (drift : ∀ t ∈ Icc (δ-C) δ,
      t + 1 ≤ displacementAt P s t ∧ displacementAt P s t ≤ t+C) :
    ∃! t, t ∈ Icc (δ-C) δ ∧ displacementAt P s t = δ := by
  have h : δ-C ≤ δ := sub_le_self _ hc
  have hl := (drift _ (left_mem_Icc.mpr h)).2
  have hu := (drift _ (right_mem_Icc.mpr h)).1
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc h (displacement_continuous P s room)
    (show δ ∈ Icc (displacementAt P s (δ-C)) (displacementAt P s δ) from
      ⟨by linarith only [hl],by linarith only [hu]⟩)
  refine ⟨t,⟨ht,et⟩,?_⟩
  rintro u ⟨hu,eu⟩
  have he := displacement_inverse_bound P s (room t ht) (room u hu)
  rw [eu,et,sub_self,sub_zero,abs_zero,zero_div] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

theorem displacement_complex (s : Fin (n+1)) {t δ : ℝ}
    (hr : ActualU03FitReality948.conjugate (solved P t) = solved P t)
    (hc : ActualU03FitReality948.conjugate P.c = P.c)
    (he : displacementAt P s t = δ) : solved P t s = P.x + (δ:ℂ) := by
  have a := congrArg Complex.im (congrFun hr s)
  change (star (solved P t s) : ℂ).im = _ at a
  have b := congrArg Complex.im (congrFun hc 0)
  change (star (P.c 0) : ℂ).im = (P.c 0).im at b
  rw [show P.c 0 = P.x by simp [OriginalFit.c,centers]] at b
  simp only [Complex.star_def,Complex.conj_im] at a b
  apply Complex.ext
  · rw [Complex.add_re,Complex.ofReal_re]
    unfold displacementAt at he
    linarith only [he]
  · rw [Complex.add_im,Complex.ofReal_im]
    linarith only [a,b]

#print axioms XuGap.SelectedSector.displacement_inverse_bound
#print axioms XuGap.SelectedSector.displacement_inverse
#print axioms XuGap.SelectedSector.displacement_complex
end XuGap.SelectedSector
