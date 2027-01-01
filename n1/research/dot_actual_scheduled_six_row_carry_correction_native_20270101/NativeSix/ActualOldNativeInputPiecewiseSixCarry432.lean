import ActualOldNativeInputCarryAbsorb432
import Mathlib.Data.Finset.Basic

/-! Separate weak and rough coarse anchors on one actual original input.
The weak branch need not hold for every site.  Rough inputs use their
own valid prices, without replacing the chosen physical cut map. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
variable {n m:ℕ} [NeZero n] [NeZero m]

theorem actualOldNativeInputPiecewiseSixCarry432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (hc:0≤X.cdc)(ht:0≤X.tc)(hcb:X.cdc≤2*X.bc)
    (weak:Finset C) (gw gr η:C→ℝ)(rw rr:CC C→ℝ)
    (hgw:∀q,0≤gw q)(hgr:∀q,0≤gr q)(hη:∀q,0<η q)
    (hGw:∀q:CC C,q.1∈weak→(∑j:CC C,|defectMatrix X.eval q j|)≤gw q.1)
    (hGr:∀q:CC C,q.1∉weak→(∑j:CC C,|defectMatrix X.eval q j|)≤gr q.1)
    (hRw:∀q:CC C,q.1∈weak→|(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|≤rw q)
    (hRr:∀q:CC C,q.1∉weak→|(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|≤rr q):
    let g:C→ℝ:=fun q=>if q∈weak then gw q else gr q
    let r:CC C→ℝ:=fun i=>if i.1∈weak then rw i else rr i
    |(∑q:C,mismatchEnergy X.eval q)+(∑q:C,defectEnergy X.eval q)|
       ≤(∑q:C,(g q+η q)*coarseBase X.eval q)
        +(∑i:CC C,r i^2/η i.1)/2 := by
  dsimp only
  have h0:∀q:C,0≤(if q∈weak then gw q else gr q) := by
    intro q; by_cases hq:q∈weak
    · simpa [hq] using hgw q
    · simpa [hq] using hgr q
  have hG:∀q:CC C,(∑j:CC C,|defectMatrix X.eval q j|)≤(if q.1∈weak then gw q.1 else gr q.1) := by
    intro q; by_cases hq:q.1∈weak
    · simpa [hq] using hGw q hq
    · simpa [hq] using hGr q hq
  have hR:∀q:CC C,|(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|≤(if q.1∈weak then rw q else rr q) := by
    intro q; by_cases hq:q.1∈weak
    · simpa [hq] using hRw q hq
    · simpa [hq] using hRr q hq
  exact actualOldNativeInputCarryCorrectionAbsorb432 X hc ht hcb (fun q=>if q∈weak then gw q else gr q) η
    (fun q=>if q.1∈weak then rw q else rr q) h0 hη hG hR

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputPiecewiseSixCarry432
