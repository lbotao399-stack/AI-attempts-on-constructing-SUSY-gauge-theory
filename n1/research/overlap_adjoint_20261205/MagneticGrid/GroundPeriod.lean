import GroundColumns

/-!
# Both charged boundary laws at the actual reflected magnetic winding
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

theorem colored_seam {a : Fin 3 → ℂ} {χ : ℝ → ℂ} {f : Vec → Spin} (l : onLine a χ)
    (h : ∀ x i, f (reflected (x+e i)) = χ (twistAngle (axisWinding i) x) • f (reflected x)) :
    periodicColor (colored a f) := by
  intro x i
  rw [colored,colored,h]
  exact (l _ _).symm

theorem reverse_period (f : Vec → Spin) (c : Fin 4 → Vec → ℂ)
    (h : ∀ i y, f (y+e i) = c i y • f y)
    (s : ∀ y, c 2 (y-e 2) = c 2 y) (nz : ∀ y, c 2 y ≠ 0)
    (x : Vec) (i : Fin 4) :
    f (reflected (x+e i)) = (if i=2 then (c i (reflected x))⁻¹
      else c i (reflected x)) • f (reflected x) := by
  rw [reflected_step]
  split_ifs with a
  · subst i
    have q := h 2 (reflected x - e 2)
    rw [sub_add_cancel,s] at q
    rw [q,inv_smul_smul₀ (nz _)]
  · exact h _ _

theorem flux_nz (x : Vec) : phase 1 2 2 x ≠ 0 :=
  norm_ne_zero_iff.mp ((XuGap.MagneticPhysicalSeam947.phase_norm 1 2 2 x).trans_ne one_ne_zero)

theorem positive_period (r : Residue) : periodicColor (positiveColumn r) := by
  apply colored_seam upper_line
  intro x i
  rw [reflected_phase]
  exact reverse_period _ _ (positiveGroundCover_seam 1 2 _ _ r)
    (fun y => by simp [phase,e,Pi.single_apply]) flux_nz _ _

theorem negative_period (r : Residue) : periodicColor (negativeColumn r) := by
  apply colored_seam lower_line
  intro x i
  rw [reflected_phase,reverse_period _ _ (negativeGroundCover_seam 1 2 _ _ r)
    (fun y => by simp [negativePhase,phase,e,Pi.single_apply])
    (fun y => by simpa [negativePhase] using flux_nz y)]
  split <;> simp [negativePhase]

theorem neutral_period (v : Spin) : periodicColor (neutralColumn v) := by
  apply colored_seam neutral_line
  intro x i
  exact (one_smul ℂ v).symm

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.colored_seam
#print axioms XuGap.MagneticGrid.reverse_period
#print axioms XuGap.MagneticGrid.flux_nz
#print axioms XuGap.MagneticGrid.positive_period
#print axioms XuGap.MagneticGrid.negative_period
#print axioms XuGap.MagneticGrid.neutral_period
