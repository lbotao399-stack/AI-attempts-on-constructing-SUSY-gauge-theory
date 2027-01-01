import ActualOldNativeFiniteBoundBank432
import ActualOldNativeGaugePhysicalCoefficientBorel432
import ActualOldNativeSectorProductBorel432
import ActualOldRegisteredOrdinaryInputCoreUnified432
/-! Borel actual six-row varying raw field. Ell is the actual finite
lifted canonical coefficient, M/N/out rows stay at same copied V,
and relaxed retained mask is the actual finite closed comparisons. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFrameRowMinimizer851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {Z:Type}[MeasurableSpace Z]
variable {N M:ℕ+}
local instance b1RowsBorelNW9416 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RowsBorelMW9416 : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)
variable (Q:Z→Config M.val)(cut:ℕ)
local notation "X"=>fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut
local notation "D"=>fun x:Z=>(X x).eval


theorem actualOldNativeMovingRowRBound432(p:RegisteredFace N.val):
    actualFiniteBounded432 (fun x:Z=>(D x).r p):=by
  exact actualFiniteBoundedComp432 (fun u:SU2=>chord u)
    (fun x:Z=>(X x).fineGroup p)
    (actualFiniteBoundedCompact432 _ actualOldCompactChordContinuous432)
theorem actualOldNativeMovingRowNBound432(b:RegisteredBond M.val):
    actualFiniteBounded432 (fun x:Z=>(D x).n b):=by
  exact actualFiniteBoundedComp432 (fun u:SU2=>chord u)
    (fun x:Z=>(X x).noiseGroup b)
    (actualFiniteBoundedCompact432 _ actualOldCompactChordContinuous432)
theorem actualOldNativeMovingRowEllBound432(a b:RegisteredFace N.val×Fin 3):
    actualFiniteBounded432 (fun x:Z=>(X x).ell a b):=
  actualFiniteBoundedComp432 _ U
    (actualFiniteBoundedCompact432 _
      (actualOldNativeCanonicalGaugeCoefficientContinuous432
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
        cut a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2))
theorem actualOldNativeMovingRowFineBound432(p:FC (RegisteredFace N.val)):
    actualFiniteBounded432 (fun x:Z=>(D x).fine p):=by
  have hf(q:RegisteredFace N.val×Fin 3):actualFiniteBounded432
      (fun x:Z=>curvature ((X x).fineGroup q.1) q.2):=
    actualFiniteBoundedComp432 (fun u:SU2=>curvature u q.2)
      (fun x:Z=>(X x).fineGroup q.1)
      (actualFiniteBoundedCompact432 _ (actualOldNativeCurvatureColorContinuous432 q.2))
  by_cases h:p.2.1=0
  · simp only [Input.eval,physicalRows,h,if_true]
    change actualFiniteBounded432 (fun x:Z=>Real.sqrt row.cdfine*curvature ((X x).fineGroup p.1) p.2.2)
    exact actualFiniteBoundedMul432 _ _ (actualFiniteBoundedConst432 _) (hf (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,h,if_false,Matrix.mulVec,dotProduct]
    apply actualFiniteBoundedSum432
    intro q
    exact actualFiniteBoundedMul432 _ _
      (actualOldNativeMovingRowEllBound432 S step row v U Ubar W Q cut (p.1,p.2.2) q) (hf q)
theorem actualOldNativeMovingFineBaseBound432(p:RegisteredFace N.val):
    actualFiniteBounded432 (fun x:Z=>fineBase (D x) p):=by
  classical
  have hr:=actualOldNativeMovingRowRBound432 S step row v U Ubar W Q cut p
  have hc:actualFiniteBounded432 (fun x:Z=>clipped row.cdfine v.bf v.t ((D x).r p)):=by
    unfold clipped
    apply actualFiniteBoundedIte432
    · simp_rw [pow_two,div_eq_mul_inv]
      exact actualFiniteBoundedMul432 _ _
        (actualFiniteBoundedMul432 _ _ (actualFiniteBoundedConst432 _)
          (actualFiniteBoundedMul432 _ _ hr hr)) (actualFiniteBoundedConst432 _)
    · exact actualFiniteBoundedMul432 _ _ (actualFiniteBoundedConst432 _) hr
  have hf:actualFiniteBounded432 (fun x:Z=>(∑c:Fin 3,((D x).fine (p,1,c))^2)/2):=by
    simp_rw [pow_two,div_eq_mul_inv]
    apply actualFiniteBoundedMul432 _ _ _ (actualFiniteBoundedConst432 _)
    apply actualFiniteBoundedSum432
    intro c
    have h:=actualOldNativeMovingRowFineBound432 S step row v U Ubar W Q cut (p,1,c)
    exact actualFiniteBoundedMul432 _ _ h h
  unfold fineBase
  exact actualFiniteBoundedAdd432 _ _ hc
    (actualFiniteBoundedIte432 _ _ _ hf (actualFiniteBoundedConst432 _))
theorem actualOldNativeMovingNoiseBaseBound432(b:RegisteredBond M.val):
    actualFiniteBounded432 (fun x:Z=>noiseBase (D x) b):=by
  have h:=actualOldNativeMovingRowNBound432 S step row v U Ubar W Q cut b
  unfold noiseBase
  simp_rw [pow_two,div_eq_mul_inv]
  exact actualFiniteBoundedMul432 _ _
    (actualFiniteBoundedMul432 _ _ (actualFiniteBoundedConst432 _)
      (actualFiniteBoundedMul432 _ _ h h)) (actualFiniteBoundedConst432 _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingFineBaseBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingNoiseBaseBound432
