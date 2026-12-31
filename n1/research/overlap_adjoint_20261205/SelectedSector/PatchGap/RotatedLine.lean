import PatchGap.Covariance

/-! Hold the test gauge fixed throughout the one-link variation. The marked color rotates at the initial vertex of the stored positive link, including inverse occurrences. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]

open ActualU1GaugeAdmissionU01
variable (g : Site n → SU2) (V : Config n) (f : Fan n S J)

variable (z : Coordinate n)

theorem rotated_line (x : Site n) (p : List Step) :
    HasDerivAt (fun t => word (gauge g (vary V z t)) (letters x p))
      (∑ i, rot (g z.1.1) i z.2 • linear (gauge g V) (z.1,i) (letters x p)) 0 := by
  rw [(path_gauge g V z (letters_path x p)).2]
  simp only [transport_word g _ (show endSigned x p = endSigned x p from rfl)]
  exact ((word_deriv V z (letters x p)).const_mul _).mul_const _

theorem Fan.rotated_line : HasDerivAt (fun t => f.inputs (gauge g (vary V z t)))
    (∑ i, rot (g z.1.1) i z.2 • f.variation (gauge g V) (z.1,i)) 0 := by
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => ?_
  have a := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (PatchGap.rotated_line g V z (f.site x) (f.route x y j)).const_smul (f.w j)).sub_const (1:Mat2)
  simp only [Finset.sum_apply,Pi.smul_apply,variation,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum] at a
  simp_rw [smul_comm (f.w _) (rot _ _ _)] at a
  exact a

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.rotated_line
#print axioms XuGap.PatchGap.Fan.rotated_line
