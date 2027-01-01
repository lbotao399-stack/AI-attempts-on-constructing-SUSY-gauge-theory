import TargetContactJets.Expansion

/-! Differentiate a complex phase with arbitrary real coordinate directions. This is the exponential convention of the actual relative Fourier tests. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
def scaleFunctional (L : Chart m →L[ℝ] ℂ) : ℂ →L[ℝ] (Chart m →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => a • L
    map_add' := fun a b => add_smul a b L
    map_smul' := fun a b => smul_assoc a b L }

theorem exponential (L : Chart m →L[ℝ] ℂ) (x : Chart m)
    {k : ℕ} (v : Fin k → Chart m) :
    iteratedFDeriv ℝ k (fun y => Complex.exp (L y)) x v =
    Complex.exp (L x) * ∏ i, L (v i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g := fun y => Complex.exp (L y)
    have f : fderiv ℝ g = scaleFunctional L ∘ g := by
      funext y
      exact (L.hasFDerivAt (x:=y)).cexp.fderiv
    have h : ContDiff ℝ k g := L.contDiff.cexp
    change iteratedFDeriv ℝ (k+1) g x v = _
    rw [iteratedFDeriv_succ_apply_right, f,
      (scaleFunctional L).iteratedFDeriv_comp_left h.contDiffAt (i:=k) le_rfl,
      Fin.prod_univ_castSucc]
    change iteratedFDeriv ℝ k (fun y => Complex.exp (L y)) x (Fin.init v) * L (v (Fin.last k)) = _
    rw [ih,mul_assoc]
    rfl

end
end TargetContactJets

#print axioms TargetContactJets.scaleFunctional
#print axioms TargetContactJets.exponential
