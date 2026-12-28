import XuGap.EvenReframe

/-!
# Both radial measurements with the original energy variable
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {O V : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : JointSpectrum H) {Ω : H} {E s t : ℝ}
    {T : ShellTranslations S.interiorCut Ω}
    {u : WeylPair} {w v : Momentum} {c : ℂ} {R : ℝ}
    {Q : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {W : ℝ → H →L[ℂ] H} {χ : CompactTransfer}
    {J : Momentum ≃ₗᵢ[ℝ] Momentum}

variable (J : Momentum ≃ₗᵢ[ℝ] Momentum)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))

def JointSpectrum.radialOrbit (M : ℝ → ℝ → H →L[ℂ] H) (t : ℝ) (E : ℝ) (x : Momentum) :=
  if h : 0 < t then
    (S.rescale (radialScale t h.le)).fullShift E (J x) (radialWord M t h.le E)
  else 0

def JointSpectrum.endOrbit (W : ℝ → H →L[ℂ] H) (E : ℝ) (x : Momentum) :=
  if h : E ∈ Ioc (0:ℝ) 1 then
    (S.rescale ⟨E,h⟩).fullShift 1 (J x)
      ((↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) • W E)
  else 0

omit [CompleteSpace H] in
include hT in
theorem JointSpectrum.measure_scale (e : GapScale) (f : 𝓢(Momentum,ℂ)) (he : 0 < E)
    (s : ℝ) (z : ℂ) (B : H →L[ℂ] H) :
    shellRead f (s*E) (fun x => (S.rescale e).fullShift E (J x) (z • B)) =
      z • T.filterAt f ((e:ℝ)*E) s B := by
  rw [← map_smul,ShellTranslations.filterAt_apply]
  simp only [shellRead,hT,S.rescale_shift e he,shellShift_apply,map_smul,smul_smul]
  simp only [mul_inv_rev]
  simp only [mul_assoc,mul_left_comm,mul_comm]

omit [CompleteSpace H] in
include hT in
theorem JointSpectrum.measure_radial (f : 𝓢(Momentum,ℂ)) (he : 0 < E) (s : ℝ)
    (ht : 0 < t) (M : ℝ → ℝ → H →L[ℂ] H) :
    shellRead f (s*(exp t*E)) (S.radialOrbit J M t (exp t*E)) =
      (↑(exp t^(4:ℝ)) : ℂ) • T.filterAt f E s (M E t) := by
  unfold radialOrbit
  simp only [dif_pos ht,radialWord]
  rw [S.measure_scale J hT _ _ (mul_pos (exp_pos _) he),radialScale_energy,
    mul_div_cancel_left₀ _ (exp_pos t).ne']

omit [CompleteSpace H] in
include hT in
theorem JointSpectrum.measure_end (f : 𝓢(Momentum,ℂ)) (he : 0 < E) (hu : E ≤ 1)
    (s : ℝ) (W : ℝ → H →L[ℂ] H) :
    shellRead f s (S.endOrbit J W E) =
      (↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) • T.filterAt f E s (W E) := by
  unfold endOrbit
  simp only [dif_pos (show E ∈ Ioc (0:ℝ) 1 from ⟨he,hu⟩)]
  simpa only [mul_one] using S.measure_scale J hT ⟨E,he,hu⟩ f zero_lt_one s
    (↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) (W E)

#print axioms XuGap.JointSpectrum.measure_scale
#print axioms XuGap.JointSpectrum.measure_radial
#print axioms XuGap.JointSpectrum.measure_end

end XuGap
