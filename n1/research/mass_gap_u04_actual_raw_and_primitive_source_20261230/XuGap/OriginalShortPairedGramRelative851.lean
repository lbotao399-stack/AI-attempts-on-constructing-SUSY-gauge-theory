import XuGap.OriginalShortGramFloor851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]
/-- Relative scalar on the same actual fixed target with a common
positive floor. No volume multiplicity, moving occupied basis, or
global interpolation of physical gauge fields. -/
theorem originalShortPairedGramRelative851
    (G H:Matrix ι ι ℂ)(κ:ℝ)(hκ:0<κ)
    (hG:(G-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef)
    (hH:(H-(κ:ℂ)•(1:Matrix ι ι ℂ)).PosSemidef):
    |Real.log H.det.re/2-Real.log G.det.re/2|≤
      (κ⁻¹/2)*∑ i,∑ j,‖(H-G) j i‖:=by
  have hp (t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1) :=
    originalShortGramConvexFloor851 G H κ t ht.1 ht.2 hG hH
  have hpos (t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1) :=
    (Complex.pos_iff.mp ((originalShortGramFloorPos851 _ κ hκ (hp t ht)).det_pos)).1
  have hreal (t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1) :
      ((G+(t:ℂ)•(H-G)).det).im=0 :=
    (Complex.pos_iff.mp ((originalShortGramFloorPos851 _ κ hκ (hp t ht)).det_pos)).2.symm
  have hInv (t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1)(i j:ι) :=
    originalShortGramInverseEntry851 _ κ hκ (hp t ht) i j
  have h:=originalShortRelativePairedLogBound851 G (H-G) κ⁻¹ hpos hreal hInv
  rw [show G+(H-G)=H by abel] at h
  exact h
#print axioms originalShortPairedGramRelative851
end
end XuGap.NativeSchwartz
