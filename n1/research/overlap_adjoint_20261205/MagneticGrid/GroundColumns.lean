import ColorDerivative

/-!
# Explicit null trials of both charges and the neutral sector
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.MagneticSpin947 (gamma)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticDiracAnticommutator947 (D)
open XuGap.MagneticNegativeFlux947 (negativeD)

theorem colored_axis (a : Fin 3 → ℂ) (v : Spin) (i : Fin 4) (j : Fin 3) :
    asSite.symm (gammaSpin i *ᵥ asSite (tint a (if i=2 then -v else v) j)) =
      a j • toSpin (gamma i v) := by
  rw [tint_eval,map_smul,mulVec_smul,map_smul]
  congr 1
  apply asSite.injective
  rw [asSite.apply_symm_apply]
  split_ifs with h
  · rw [map_neg,map_neg,mulVec_neg]
    change -(gammaSpin i *ᵥ toPhysical v) = toPhysical (gamma i v)
    rw [reflected_gamma,if_pos h,neg_neg]
  · change gammaSpin i *ᵥ toPhysical v = toPhysical (gamma i v)
    rw [reflected_gamma,if_neg h]

theorem colored_null {a : Fin 3 → ℂ} {χ : ℝ → ℂ} {c : Fin 4 → Vec → ℂ}
    (l : onLine a χ) (d : lineDerivative χ c) {f : Vec → Spin} (h : ContDiff ℝ 2 f)
    (z : ∀ y, (∑ i, gamma i (cov c i f y)) = 0) : harmonic 0 (colored a f) := by
  intro x j
  unfold physicalSlash
  simp_rw [colored_derivative l d h,colored_axis,←Finset.smul_sum,←map_sum,z,map_zero,smul_zero]

abbrev Residue := Fin 1 × Fin 2
def positiveColumn (r : Residue) : Vec → Fiber :=
  colored upper (positiveGroundCover 1 2 (by norm_num) (by norm_num) r)
def negativeColumn (r : Residue) : Vec → Fiber :=
  colored lowerColor (negativeGroundCover 1 2 (by norm_num) (by norm_num) r)
def neutralColumn (v : Spin) : Vec → Fiber := colored neutral (fun _ => v)

theorem positive_smooth (r : Residue) : ContDiff ℝ 2 (positiveColumn r) :=
  colored_regular _ (positiveGroundCover_contDiff_two _ _ _ _ _)

theorem negative_smooth (r : Residue) : ContDiff ℝ 2 (negativeColumn r) :=
  colored_regular _ (negativeGroundCover_contDiff_two _ _ _ _ _)

theorem neutral_smooth (v : Spin) : ContDiff ℝ 2 (neutralColumn v) :=
  colored_regular _ contDiff_const

theorem positive_null (r : Residue) : harmonic 0 (positiveColumn r) := by
  apply colored_null upper_line positive_derivative (positiveGroundCover_contDiff_two _ _ _ _ _)
  intro y
  obtain ⟨a,b⟩ := positiveGroundCover_null 1 2 (by norm_num) (by norm_num) r y
  unfold D at a b
  rw [Fin.sum_univ_four,add_assoc _ (XuGap.MagneticSpin947.gamma 2 _),a,b,add_zero]

theorem negative_null (r : Residue) : harmonic 0 (negativeColumn r) := by
  apply colored_null lower_line negative_derivative (negativeGroundCover_contDiff_two _ _ _ _ _)
  intro y
  obtain ⟨a,b⟩ := negativeGroundCover_null 1 2 (by norm_num) (by norm_num) r y
  unfold negativeD at a b
  rw [Fin.sum_univ_four,add_assoc _ (XuGap.MagneticSpin947.gamma 2 _),a,b,add_zero]

theorem neutral_null (v : Spin) : harmonic 0 (neutralColumn v) := by
  have d : lineDerivative (fun _ => 1) (fun _ _ => 0) := by
    refine ⟨rfl,fun x i => ?_⟩
    simp only [neg_zero,ite_self]
    exact hasDerivAt_const _ _
  apply colored_null neutral_line d contDiff_const
  intro y
  apply Finset.sum_eq_zero
  intro i _
  simp [cov,pD]
  exact (map_zero (XuGap.MagneticGammaHermitian947.gammaLI i))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.colored_axis
#print axioms XuGap.MagneticGrid.colored_null
#print axioms XuGap.MagneticGrid.positive_smooth
#print axioms XuGap.MagneticGrid.negative_smooth
#print axioms XuGap.MagneticGrid.neutral_smooth
#print axioms XuGap.MagneticGrid.positive_null
#print axioms XuGap.MagneticGrid.negative_null
#print axioms XuGap.MagneticGrid.neutral_null
