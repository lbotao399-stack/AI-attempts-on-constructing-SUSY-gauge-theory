import OriginalActualEnergyOccurrence851
import Mathlib.Tactic.Ring

/-! Missing actual first parent-group alias. The true original
six anchored rows and weighted affine current/mean occurrences
are kept. No analytic smallness or cut identity asserted by
this grouping alone. Source candidate; original imports need replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators
variable {F B C K H:Type*}
  [Fintype F][Fintype B][Fintype C][Fintype K][Fintype H][DecidableEq C]

/-- Exact physical raw parent of the original two-by-three
fine affine rows and the original three noise rows. -/
def actualFirstAffineParent432 (a:InputRow F B):RawRow F B C K:=
  match a with
  | .inl p=>.inl p.1
  | .inr b=>.inr (.inl b.1)

def actualFirstWholeParentSelected432
    (sf:H→F→Bool)(sb:H→B→Bool)(h:H):InputRow F B→Bool
  | .inl p=>sf h p.1
  | .inr b=>sb h b.1

/-- Exactly one raw parent plus its actual selected negative
current affine squares. Current already includes sqrt(w).
The mean argument is retained to match the original client;
positive mean is NOT inserted in this key. -/
def actualFirstPairedRawEnergy432
    (D:H→Rows F B C K)(w:H→ℝ)(sf:H→F→Bool)(sb:H→B→Bool)
    (current mean:H→InputRow F B→ℝ)(h:H)(p:RawRow F B C K):ℝ:=
  w h*rawValue (D h) p -
  match p with
  | .inl f=>if sf h f then (∑ i:Fin 2,∑c:Fin 3,(current h (.inl (f,i,c)))^2)/2 else 0
  | .inr (.inl b)=>if sb h b then (∑ c:Fin 3,(current h (.inr (b,c)))^2)/2 else 0
  | _=>0

/-- Original separate positive mean affine occurrence, already
sqrt-channel weighted. Same whole parent selection. -/
def actualFirstPositiveMeanEnergy432
    (D:H→Rows F B C K)(w:H→ℝ)(sf:H→F→Bool)(sb:H→B→Bool)
    (current mean:H→InputRow F B→ℝ)(h:H)(p:InputRow F B):ℝ:=
  if actualFirstWholeParentSelected432 sf sb h p then (mean h p)^2/2 else 0

theorem actualFirstPairedRawEnergy_all432
    (D:H→Rows F B C K)(w:H→ℝ)(sf:H→F→Bool)(sb:H→B→Bool)
    (current mean:H→InputRow F B→ℝ):
    (∑h,((∑p:RawRow F B C K,actualFirstPairedRawEnergy432 D w sf sb current mean h p)+
      (∑p:InputRow F B,actualFirstPositiveMeanEnergy432 D w sf sb current mean h p)))=
      ∑l:EnergyRow H F B C K (InputRow F B),
        energyValue D w (actualFirstWholeParentSelected432 sf sb) current mean l:=by
  classical
  simp only [EnergyRow,Fintype.sum_prod_type,Fintype.sum_sum_type,energyValue]
  apply Finset.sum_congr rfl
  intro h _
  simp only [actualFirstPairedRawEnergy432,actualFirstPositiveMeanEnergy432,
    actualFirstWholeParentSelected432,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [Finset.sum_sub_distrib]
  have hf (p:F) :
      (if sf h p then (∑i:Fin 2,∑c:Fin 3,(current h (.inl (p,i,c)))^2)/2 else 0)
      = ∑i:Fin 2,∑c:Fin 3,
        if sf h p then (current h (.inl (p,i,c)))^2/2 else 0 :=by
    cases hsf:sf h p <;> simp [hsf,Finset.sum_div]
  have hb (p:B) :
      (if sb h p then (∑c:Fin 3,(current h (.inr (p,c)))^2)/2 else 0)
      = ∑c:Fin 3,if sb h p then (current h (.inr (p,c)))^2/2 else 0 :=by
    cases hsb:sb h p <;> simp [hsb,Finset.sum_div]
  simp_rw [hf,hb]
  have hnegf (p:F)(i:Fin 2)(c:Fin 3):
      (if sf h p then -(current h (.inl (p,i,c)))^2/2 else 0)
      = -(if sf h p then (current h (.inl (p,i,c)))^2/2 else 0) :=by
    cases sf h p <;> simp
  have hnegb (p:B)(c:Fin 3):
      (if sb h p then -(current h (.inr (p,c)))^2/2 else 0)
      = -(if sb h p then (current h (.inr (p,c)))^2/2 else 0) :=by
    cases sb h p <;> simp
  simp_rw [hnegf,hnegb,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
  simp only [sub_zero]
  ring

end Step17Source.Occupied.Marked
