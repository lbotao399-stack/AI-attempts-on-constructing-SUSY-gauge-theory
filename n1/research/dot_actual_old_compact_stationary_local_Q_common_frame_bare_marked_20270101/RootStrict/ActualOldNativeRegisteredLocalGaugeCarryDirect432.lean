import ActualOldRegisteredGaugeAbsoluteReturnSameScheduled432
import ActualOldNativeInputPiecewiseSixCarry432

/-! Return rowwise local common coarse/fine-parent gauges to one original
physical cut map, with no global weak gauge or invariance of a row L1 norm.
Each weak anchor supplies all three color bounds in its OWN chosen gauge;
the true original row prices cost factors 9 and 3. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C"=>RegisteredFace M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
variable (g:RegisteredFace M.val→XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2)
local notation "gf"=>fun (q:RegisteredFace M.val) (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)=>g q (physicalParent (m:=M.val) step.L x)
local notation "Y"=>fun q:RegisteredFace M.val=>registeredOrdinaryInput S step row v
  (actualOldLocalGaugeField432 (gf q) U) (actualOldLocalGaugeField432 (gf q) Ubar)
  (actualOldLocalGaugeField432 (g q) W) (actualOldLocalGaugeField432 (g q) Q) R


include hNM in
theorem actualOldNativeRegisteredLocalGaugeDefectRows432
    (weak:Finset C)(gw:C→ℝ)(hgw:∀q,0≤gw q)
    (hGw:∀q:C,q∈weak→∀k:Fin 2,∀a:Fin 3,
      (∑j:CC C,|defectMatrix (Y q).eval (q,k,a) j|)≤gw q)
    (q:CC C)(hq:q.1∈weak):
    (∑j:CC C,|defectMatrix (X).eval q j|)≤9*gw q.1 := by
  exact actualOldRegisteredDefectGaugeReturn432 (N:=N) (M:=M)
    steps step row hNM v U Ubar W Q R (g q.1) q.1 q.2.1
    (gw q.1) (hgw q.1) (hGw q.1 hq q.2.1) q.2.2

include hNM in
theorem actualOldNativeRegisteredLocalGaugeMismatchRows432
    (weak:Finset C)(rw:C→Fin 2→ℝ)
    (hRw:∀q:C,q∈weak→∀k:Fin 2,∀a:Fin 3,
      |(((Y q).M.transpose *ᵥ eAll (Y q).eval) (q,k,a))-(Y q).eval.coarse (q,k,a)|≤rw q k)
    (q:CC C)(hq:q.1∈weak):
    |((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤3*rw q.1 q.2.1 := by
  have h0 : 0 ≤ rw q.1 q.2.1 := (abs_nonneg _).trans (hRw q.1 hq q.2.1 0)
  exact actualOldRegisteredMismatchGaugeReturn432 (N:=N) (M:=M)
    steps step row hNM v U Ubar W Q R (g q.1) q.1 q.2.1
    (rw q.1 q.2.1) h0 (hRw q.1 hq q.2.1) q.2.2

include hNM in
theorem actualOldNativeRegisteredLocalGaugeCarryDirect432
    (hc:0≤(X).cdc)(ht:0≤(X).tc)(hcb:(X).cdc≤2*(X).bc)
    (weak:Finset C)(gw gr ν:C→ℝ)(rw:C→Fin 2→ℝ)(rr:CC C→ℝ)
    (hgw:∀q,0≤gw q)(hgr:∀q,0≤gr q)(hν:∀q,0<ν q)
    (hGw:∀q:C,q∈weak→∀k:Fin 2,∀a:Fin 3,
      (∑j:CC C,|defectMatrix (Y q).eval (q,k,a) j|)≤gw q)
    (hRw:∀q:C,q∈weak→∀k:Fin 2,∀a:Fin 3,
      |(((Y q).M.transpose *ᵥ eAll (Y q).eval) (q,k,a))-(Y q).eval.coarse (q,k,a)|≤rw q k)
    (hGr:∀q:CC C,q.1∉weak→(∑j:CC C,|defectMatrix (X).eval q j|)≤gr q.1)
    (hRr:∀q:CC C,q.1∉weak→|((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤rr q):
    let gPrice:C→ℝ:=fun q=>if q∈weak then 9*gw q else gr q
    let rPrice:CC C→ℝ:=fun i=>if i.1∈weak then 3*rw i.1 i.2.1 else rr i
    |(∑q:C,mismatchEnergy (X).eval q)+(∑q:C,defectEnergy (X).eval q)|
    ≤ (∑q:C,(gPrice q+ν q)*coarseBase (X).eval q)
      +(∑i:CC C,rPrice i^2/ν i.1)/2 := by
  exact actualOldNativeInputPiecewiseSixCarry432 (X) hc ht hcb weak
    (fun q=>9*gw q) gr ν (fun i=>3*rw i.1 i.2.1) rr
    (fun q=>mul_nonneg (by norm_num) (hgw q)) hgr hν
    (actualOldNativeRegisteredLocalGaugeDefectRows432 (N:=N) (M:=M) steps step row hNM v U Ubar W Q R g weak gw hgw hGw) hGr
    (actualOldNativeRegisteredLocalGaugeMismatchRows432 (N:=N) (M:=M) steps step row hNM v U Ubar W Q R g weak rw hRw) hRr

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredLocalGaugeDefectRows432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredLocalGaugeMismatchRows432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredLocalGaugeCarryDirect432
