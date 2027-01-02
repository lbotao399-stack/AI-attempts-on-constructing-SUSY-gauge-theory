import ActualOldNativeAlignedScheduledWickObserver432
import ActualOldRawP3Coefficients432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851 OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948 Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)(U0:Config n)
variable (keep:ActualOldNativePrimitiveKeep432 (R.paths cutF cutC η K a wave U0))
local notation "B"=>R.resolved cutF cutC η K a wave U0 keep

theorem rawP3ActualHeldMinusCoeffZero432(U:Config n)(i j:Slot n)(hi:i.2.1.val<2)
 (p:((B).minus.at U).Path i j):((B).minus.at U).coef i j p=0:=by
 have hs:((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-gradingSpin)) i.2.1 j.2.1=0:=by
   rcases i with ⟨x,s,c⟩; rcases j with ⟨y,t,d⟩
   change s.val<2 at hi
   fin_cases s <;> try fin_cases t <;> try norm_num [gradingSpin,Matrix.one_apply] at hi ⊢
   all_goals (simp only [Fin.val_mk] at hi; omega)
 change (if i.1=j.1 then (((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-gradingSpin)) i.2.1 j.2.1) • (1:ActualColorBlock) else 0) i.2.2 j.2.2=0
 rw [hs]
 split <;> simp

theorem rawP3ActualHeldPlusCoeffZero432(U:Config n)(i j:Slot n)(hi : 2 ≤ i.2.1.val)
 (p:((B).plus.at U).Path i j):((B).plus.at U).coef i j p=0:=by
 have hs:((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)+gradingSpin)) i.2.1 j.2.1=0:=by
   rcases i with ⟨x,s,c⟩; rcases j with ⟨y,t,d⟩
   change 2 ≤ s.val at hi
   fin_cases s <;> try fin_cases t <;> try norm_num [gradingSpin,Matrix.one_apply] at hi ⊢
   all_goals (simp only [Fin.val_mk] at hi; omega)
 change (if i.1=j.1 then (((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)+gradingSpin)) i.2.1 j.2.1) • (1:ActualColorBlock) else 0) i.2.2 j.2.2=0
 rw [hs]
 split <;> simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawP3ActualHeldMinusCoeffZero432
#print axioms Step17Source.Occupied.Marked.rawP3ActualHeldPlusCoeffZero432
