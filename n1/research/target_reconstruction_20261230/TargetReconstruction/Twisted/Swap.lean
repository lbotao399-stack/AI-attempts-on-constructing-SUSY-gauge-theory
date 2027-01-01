import TargetReconstruction.Twisted.SwapGluino

/-! # Exchange of axes in the signed integral and transport of the flux to the (1,3) planes -/

namespace TargetReconstruction.Step05
open Matrix Complex MeasureTheory Paper
noncomputable section
variable {N : ℕ+}

private lemma integral_swap (i j : Fin 4) {f g : GaugeField N → ℂ}
    (h : ∀ U, f U = g (permuteGauge (Equiv.swap i j) U)) :
    ∫ U, f U ∂gaugeMeasure N = ∫ U, g U ∂gaugeMeasure N := by
  rw [show f = g ∘ permuteGauge (Equiv.swap i j) from funext h]
  exact (actual_axis_permutation_Haar (Equiv.swap i j)).integral_comp
    (axisSwapGaugeMeasurableEquiv i j).measurableEmbedding g

theorem swapSigned : SwapSigned := by
  intro N β c u m s i j hc
  by_cases h : i = j
  · subst j
    rw [Equiv.swap_self]
    rfl
  unfold signedIntegral
  apply integral_swap i j
  intro U
  simp only [boxWeight, Bool.false_eq_true, if_false, actual_axis_permutation_wilsonWeight _ β hc,
    signedIntegrand_swap i j h s]

private abbrev exchange : Equiv.Perm (Fin 4) := Equiv.swap 0 3

/-- Keep increasing pairs increasing, reversing the face when necessary. -/
private def face (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if p.1 < p.2 ↔ exchange p.1 < exchange p.2 then (exchange p.1, exchange p.2)
  else (exchange p.2, exchange p.1)

private def faceEquiv : Equiv.Perm (Fin 4 × Fin 4) :=
  have h : ∀ i j, face (face (i,j)) = (i,j) := by decide
  ⟨face, face, fun p => h p.1 p.2, fun p => h p.1 p.2⟩

private lemma face_sign (x : Paper.Lattice N) (i j : Fin 4) :
    fluxSign (permuteSite exchange x) (face (i,j)).1 (face (i,j)).2 = cornerSign x i j := by
  have axes : ∀ i j, (face (i,j)).1 = 0 ∧ (face (i,j)).2 = 1 ↔ i = 1 ∧ j = 3 := by decide
  unfold fluxSign cornerSign
  apply if_congr _ rfl rfl
  rw [← and_assoc, axes, show permuteSite exchange x 0 = x 3 from rfl,
    show permuteSite exchange x 1 = x 1 from rfl, @and_comm (x 3 = 0) (x 1 = 0), and_assoc]

private lemma corner_inv (x : Paper.Lattice N) (i j : Fin 4) (g : SU2) :
    cornerSign x i j * g⁻¹ = (cornerSign x i j * g)⁻¹ := by
  unfold cornerSign
  split
  · have sq : minusOne * minusOne = 1 := by
      apply Subtype.ext
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
      simp
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right sq]
    apply Subtype.ext
    change -1 * (g⁻¹).val = (g⁻¹).val * -1
    simp
  · simp

private lemma corner_swap (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (U : GaugeField N) :
    cornerWeight β c (permuteGauge exchange U) = twistedWeight β c U := by
  unfold cornerWeight twistedWeight
  apply Fintype.prod_equiv (Equiv.prodCongr (permuteSiteEquiv exchange) faceEquiv)
  rintro ⟨x,i,j⟩
  change (if i < j then singleWilsonFactor β c
      (cornerSign x i j * plaquette (permuteGauge exchange U) x i j) else 1) =
    (if (face (i,j)).1 < (face (i,j)).2 then singleWilsonFactor β c
      (fluxSign (permuteSite exchange x) (face (i,j)).1 (face (i,j)).2 *
        plaquette U (permuteSite exchange x) (face (i,j)).1 (face (i,j)).2) else 1)
  have order : ∀ i j, (face (i,j)).1 < (face (i,j)).2 ↔ i < j := by decide
  simp only [order, face_sign, actual_plaquette_permutation]
  unfold face
  split_ifs <;> try rfl
  dsimp only
  rw [actual_plaquette_swap_axes U _ (exchange i) (exchange j), corner_inv, singleWilsonFactor_inv β hc]

theorem swapFlux : SwapFlux := by
  intro N β c u m hc
  unfold twistedAuxIntegral signedIntegral
  apply integral_swap 0 3
  intro U
  change ((twistedWeight β c U * periodicAuxWeight u (fermionLinks U) : ℝ) : ℂ) * _ =
    (cornerWeight β c (permuteGauge exchange U) : ℂ) *
      signedIntegrand u m (fun _ => false) (permuteGauge exchange U)
  rw [corner_swap β hc, ← signedIntegrand_swap 0 3 (by decide), ofReal_mul, mul_assoc]
  rfl

end
end TargetReconstruction.Step05
