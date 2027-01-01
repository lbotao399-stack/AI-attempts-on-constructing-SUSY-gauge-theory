import ActualOldRegisteredPathGaugeCovariance432
import ActualOldRawLocalGaugeTaggedPredictor432

/-! Actual mixed M_f uses its real centered parent and prescribed
fine path to the actual coarse source root. The same proof-gauge
transport applies before the true finite lifted sum. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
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
    (fun i j=>registeredOrdinaryMf S step row (actualOldLocalGaugeField432 g Ubar) R x y a b i j)=
      Ad(g x)*(fun i j=>registeredOrdinaryMf S step row Ubar R x y a b i j)*
        (Ad(g(fineCenter step.L step.hL hNM y)))ᵀ:=by
  classical
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  let sym:=restrictActualRealMomentum (actualOrdinaryMfCell S step row r)
  let path:=fun z:LiftVector=>canonicalRoute (registeredMixedDisplacement step.L r z)
  let A0:=fun u:Fin 4→Fin(2*R+1)=>
    if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
      (fun i j=>actualPrescribedGaugePathCoefficient sym (boundedLiftVector R u) Ubar R x
        (path (boundedLiftVector R u)) a b i j) else (0:Matrix (Fin 3) (Fin 3) ℝ)
  let A1:=fun u:Fin 4→Fin(2*R+1)=>
    if registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y then
      (fun i j=>actualPrescribedGaugePathCoefficient sym (boundedLiftVector R u)
        (actualOldLocalGaugeField432 g Ubar) R x (path (boundedLiftVector R u)) a b i j)
      else (0:Matrix (Fin 3) (Fin 3) ℝ)
  have hA:∀u,A1 u=Ad(g x)*A0 u*(Ad(g(fineCenter step.L step.hL hNM y)))ᵀ:=by
    intro u
    by_cases h:registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y
    · simp only [A1,A0,h,if_true]
      rw [actualOldGaugePathCoefficientBlock432,actualOldRegisteredMixedEndpoint432 step hNM x y _ h]
    · simp [A1,A0,h]
  have hsum:∑u,A1 u=Ad(g x)*(∑u,A0 u)*(Ad(g(fineCenter step.L step.hL hNM y)))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun u _=>hA u)
  convert hsum using 1 <;> ext i j <;>
    simp [A0,A1,r,path,sym,registeredOrdinaryMf,actualOrdinaryMfPhysicalPath,Finset.sum_apply]

end
end Step17Source.Occupied.Marked
