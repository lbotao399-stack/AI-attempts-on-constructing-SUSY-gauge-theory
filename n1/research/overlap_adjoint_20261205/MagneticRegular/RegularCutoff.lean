import RegularScalar

/-!
# Recover the spin-color column and localize on expanding compact balls
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}

theorem compact_cover_smooth (hu : LocallyIntegrable u) (t : weakCover ε u)
    {χ : Vec → ℝ} (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ) :
    ∃ v : Vec → Fiber, ContDiff ℝ ∞ v ∧ ∀ᵐ x, v x = χ x • u x := by
  let B := stdOrthonormalBasis ℂ Fiber
  choose g c h using fun i => paired_components hu t a b (B i)
  refine ⟨fun x => ∑ i, g i x • B i,?_,?_⟩
  · exact ContDiff.sum fun i _ => regular_scale (c i) contDiff_const
  filter_upwards [ae_all_iff.mpr h] with x l
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => z • B i)
    ((l i).trans (B.repr_apply_apply (χ x • u x) i).symm)).trans (B.sum_repr _)

def regularWindow (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) :=
  ⟨n+1,n+2,by positivity,by linarith⟩

def coverWindow (n : ℕ) (x : Vec) := regularWindow n (flatCoordinates.symm x)

theorem cover_window (n : ℕ) :
    ContDiff ℝ ∞ (coverWindow n) ∧ HasCompactSupport (coverWindow n) := by
  refine ⟨(regularWindow n).contDiff.comp flatCoordinates.symm.contDiff,?_⟩
  exact (regularWindow n).hasCompactSupport.comp_isClosedEmbedding
    flatCoordinates.symm.toHomeomorph.isClosedEmbedding

theorem cover_window_one (x : Vec) : ∃ n : ℕ, ∀ᶠ y in 𝓝 x, coverWindow n y = 1 := by
  obtain ⟨n,h⟩ := exists_nat_gt ‖flatCoordinates.symm x‖
  have t : ∀ᶠ y in 𝓝 x, ‖flatCoordinates.symm y‖ < n :=
    flatCoordinates.symm.continuous.norm.continuousAt.eventually (gt_mem_nhds h)
  refine ⟨n,?_⟩
  filter_upwards [t] with y q
  apply (regularWindow n).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  change _ ≤ (n:ℝ)+1
  linarith

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.compact_cover_smooth
#print axioms XuGap.MagneticGrid.cover_window
#print axioms XuGap.MagneticGrid.cover_window_one
