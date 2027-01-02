import B7ActualOldAnalyticPairedRawEnergy432
import ActualCrossPrimaryShortAffineReplayJan02

/-! Same literal original short Raw/Mean Mayer exponent
after replaying the physical selected profile and the actual
finite same-parent affine rows. In particular an original
RawShort fine parent owns six rows, noise parent three,
coarse/complement none; no arbitrary equality of full energy
bank or all outside selected rows. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype H][DecidableEq C]
variable (D D':H→Rows F B C K)
variable (w w':H→ℝ)
variable (selected selected':H→InputRow F B→Bool)
variable (cur cur' mean mean':H→InputRow F B→ℝ)
variable (h:H)(p:RawRow F B C K)
def actualIntrinsicRawShortAffineChildrenJan02:RawRow F B C K→List (InputRow F B)
  | .inl p=>(List.finRange 2).flatMap fun i=>(List.finRange 3).map fun c=>.inl (p,i,c)
  | .inr (.inl b)=>(List.finRange 3).map fun c=>.inr (b,c)
  | .inr (.inr _)=>[]

theorem actualIntrinsicRawShortEnergyReplayJan02
    (hw:w h=w' h)
    (hraw:actualOldAnalyticRawValue432 (D h) p=actualOldAnalyticRawValue432 (D' h) p)
    (hsel:∀a∈actualIntrinsicRawShortAffineChildrenJan02 p,selected h a=selected' h a)
    (hcur:∀a∈actualIntrinsicRawShortAffineChildrenJan02 p,selected h a=true→cur h a=cur' h a):
    actualOldAnalyticPairedRawEnergy432 D w selected cur h p=
      actualOldAnalyticPairedRawEnergy432 D' w' selected' cur' h p:=by
  have hn:∀a∈actualIntrinsicRawShortAffineChildrenJan02 p,
      actualOldAffineNegValue432 selected cur h a=actualOldAffineNegValue432 selected' cur' h a:=by
    intro a ha
    unfold actualOldAffineNegValue432
    rw [←hsel a ha]
    split
    · rename_i hs
      rw [hcur a ha hs]
    · rfl
  rcases p with p|b|q
  · unfold actualOldAnalyticPairedRawEnergy432
    rw [hw,hraw]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro c _
    exact hn (.inl (p,i,c)) (by simp [actualIntrinsicRawShortAffineChildrenJan02])
  · unfold actualOldAnalyticPairedRawEnergy432
    rw [hw,hraw]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    exact hn (.inr (b,c)) (by simp [actualIntrinsicRawShortAffineChildrenJan02])
  · simp [actualOldAnalyticPairedRawEnergy432,hw,hraw]

theorem actualIntrinsicMeanShortEnergyReplayJan02(a:InputRow F B)
    (hs:selected h a=selected' h a)
    (hm:selected h a=true→mean h a=mean' h a):
    actualOldAnalyticMeanEnergy432 selected mean h a=
      actualOldAnalyticMeanEnergy432 selected' mean' h a:=by
  unfold actualOldAnalyticMeanEnergy432
  rw [←hs]
  split
  · rename_i hsel
    rw [hm hsel]
  · rfl
end
end Step17Source.Occupied.Marked
