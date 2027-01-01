import ActualOldRegisteredSameLevelGaugeCoreUnified432
import ActualOldBareHistoryDefinitionCore432

/-! Actual original registered six physical M/N/ell coefficients
under the same proof-only cell-constant gauge. All noncolor labels
are unchanged, including doubled face and complement order. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S"=>actualOldDiagonalHistory432 steps
variable (hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site M.val→SU2)
local notation "gf"=>fun x:Site N.val=>g (physicalParent (m:=M.val) step.L x)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v
  (actualOldLocalGaugeField432 gf U) (actualOldLocalGaugeField432 gf Ubar)
  (actualOldLocalGaugeField432 g W) (actualOldLocalGaugeField432 g Q) R

include hNM in
theorem actualOldRegisteredMFGaugeColor432(p:F)(j:Fin 2)(q:C)(k:Fin 2):
    (Matrix.of (fun a b=>(Y).M (.inl (p,j,a)) (q,k,b)))=
      Ad ((gf) p.1)*(Matrix.of (fun a b=>(X).M (.inl (p,j,a)) (q,k,b)))*(Ad (g q.1))ᵀ:=by
  have h:=actualOldRegisteredMfGaugeBlock432 S step row hNM Ubar gf R p.1 q.1
    (registeredDoubledFace p.2 j) (registeredDoubledFace q.2 k)
  simp only [XuGap.ActualRepairCompatiblePair851.fineCenterParent] at h
  exact h

theorem actualOldRegisteredMNGaugeColor432(p:B)(q:C)(k:Fin 2):
    (Matrix.of (fun a b=>(Y).M (.inr (p,a)) (q,k,b)))=
      Ad (g p.1)*(Matrix.of (fun a b=>(X).M (.inr (p,a)) (q,k,b)))*(Ad (g q.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualOrdinaryMn S step row)) W g (R/step.L)
    p.1 q.1 p.2 (registeredDoubledFace q.2 k)

theorem actualOldRegisteredNGaugeColor432(p:Site M.val)(j:HistComplement)(q:C)(k:Fin 2):
    (Matrix.of (fun a b=>(Y).N (p,j,a) (q,k,b)))=
      Ad (g p)*(Matrix.of (fun a b=>(X).N (p,j,a) (q,k,b)))*(Ad (g q.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualOrdinaryN S step row)) W g (R/step.L)
    p q.1 j (registeredDoubledFace q.2 k)

theorem actualOldRegisteredEllGaugeColor432(p q:F):
    (Matrix.of (fun a b=>(Y).ell (p,a) (q,b)))=
      Ad ((gf) p.1)*(Matrix.of (fun a b=>(X).ell (p,a) (q,b)))*(Ad ((gf) q.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
    U gf R p.1 q.1 p.2 q.2

theorem actualOldRegisteredEllCoarseGaugeColor432(p q:C):
    (Matrix.of (fun a b=>(Y).ellc (p,a) (q,b)))=
      Ad (g p.1)*(Matrix.of (fun a b=>(X).ellc (p,a) (q,b)))*(Ad (g q.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
      row.σout row.cdout row.outRoot)) W g (R/step.L) p.1 q.1 p.2 q.2

end
end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMFGaugeColor432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMNGaugeColor432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredNGaugeColor432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredEllGaugeColor432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredEllCoarseGaugeColor432
