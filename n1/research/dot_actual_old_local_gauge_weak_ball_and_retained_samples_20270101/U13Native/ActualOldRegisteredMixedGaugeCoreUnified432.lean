import ActualOldRegisterPositiveRowsUnified432
import ActualOldRegisteredPathGaugeCoreUnified432

/-! Literal registered ordinary M_f of corrected incoming history T,
actual prescribed contour J, and actual mixed centered finite path.
Its exact physical color covariance needs no positivity hypothesis. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (hNM:N.val=step.L*M.val)(Ubar:Config N.val)(g:Site N.val→SU2)(R:ℕ)

theorem actualOldRegisteredMfGaugeBlock432(x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo):
    (Matrix.of (fun i j=>registeredOrdinaryMf S step row (actualOldLocalGaugeField432 g Ubar) R x y a b i j))=
      Ad (g x)*(Matrix.of (fun i j=>registeredOrdinaryMf S step row Ubar R x y a b i j))*
        (Ad (g (fineCenter step.L step.hL hNM y)))ᵀ:=by
  classical
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  let sym:=restrictActualRealMomentum (actualOrdinaryMfCell S step row r)
  let path:=fun z:LiftVector=>canonicalRoute (registeredMixedDisplacement step.L r z)
  let A0:=fun u:Fin 4→Fin (2*R+1)=>
    if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
      Matrix.of (fun i j=>actualPrescribedGaugePathCoefficient sym (boundedLiftVector R u) Ubar R x
        (path (boundedLiftVector R u)) a b i j) else (0:Matrix (Fin 3) (Fin 3) ℝ)
  let A1:=fun u:Fin 4→Fin (2*R+1)=>
    if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
      Matrix.of (fun i j=>actualPrescribedGaugePathCoefficient sym (boundedLiftVector R u)
        (actualOldLocalGaugeField432 g Ubar) R x (path (boundedLiftVector R u)) a b i j)
      else (0:Matrix (Fin 3) (Fin 3) ℝ)
  have hA:∀u,A1 u=Ad (g x)*A0 u*(Ad (g (fineCenter step.L step.hL hNM y)))ᵀ:=by
    intro u
    by_cases h:registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y
    · simp only [A1,A0,if_pos h]
      rw [actualOldGaugePathCoefficientBlock432]
      change _*(Ad (g (endSigned x (path (boundedLiftVector R u)))))ᵀ=_
      rw [actualOldRegisteredMixedEndpoint432 step hNM x y _ h]
    · simp [A1,A0,h]
  have hsum:∑u,A1 u=Ad (g x)*(∑u,A0 u)*(Ad (g (fineCenter step.L step.hL hNM y)))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun u _=>hA u)
  have h0:(Matrix.of (fun i j=>registeredOrdinaryMf S step row Ubar R x y a b i j))=∑u,A0 u:=by
    ext i j
    simp only [registeredOrdinaryMf,Matrix.of_apply,Matrix.sum_apply,A0,r,sym,path]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp [actualOrdinaryMfPhysicalPath]
  have h1:(Matrix.of (fun i j=>registeredOrdinaryMf S step row (actualOldLocalGaugeField432 g Ubar) R x y a b i j))=∑u,A1 u:=by
    ext i j
    simp only [registeredOrdinaryMf,Matrix.of_apply,Matrix.sum_apply,A1,r,sym,path]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp [actualOrdinaryMfPhysicalPath]
  rw [h0,h1,hsum]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMfGaugeBlock432
