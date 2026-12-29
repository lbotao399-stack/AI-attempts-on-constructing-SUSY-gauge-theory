import XuGap.ActualPresectorChargeCut
import XuGap.ActualCommonRNChargeRoster
namespace XuGap
noncomputable section
open Finset
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (G:Superalgebra S.resolution.smooth) (r:EnergyCut (G.P 0) S.cut)
def originalRNPhysicalBandCore851 (k:ℕ) (v:H):S.resolution.smooth:=
  ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
theorem originalRNPhysicalBandCut851 (k:ℕ):
    S.resolution.band k=if k=0 then S.cut 1 else S.cut ((k:ℝ)+1)-S.cut k:=by
  by_cases hk:k=0
  · subst k
    change S.read (sliceSymbol 0)=S.cut 1
    rw [slice_zero]
    rfl
  · rw [if_neg hk]
    change S.read (sliceSymbol k)=_
    rw [JointSpectrum.cut,JointSpectrum.cut,←S.sub (energySymbol_bounded _) (energySymbol_bounded _)]
    congr 1
    funext p
    by_cases hp:p.1≤k
    · have he:p.1≤(k:ℝ)+1:=by linarith
      simp [sliceSymbol,energySymbol,hk,not_lt_of_ge hp,hp,he]
    · simp [sliceSymbol,energySymbol,hk,hp,lt_of_not_ge hp]
theorem originalRNPhysicalBandCutSupport851 (k:ℕ):
    S.cut ((k:ℝ)+1)*S.resolution.band k=S.resolution.band k:=by
  change S.read (energySymbol ((k:ℝ)+1))*S.read (sliceSymbol k)=_
  rw [←S.mul (energySymbol_bounded _) (slice_bounded _)]
  congr 1
  funext p
  by_cases h:p.1≤(k:ℝ)+1 <;> simp [sliceSymbol,energySymbol,h]

variable (A:Module.End ℂ S.resolution.smooth)
 (hA:∀ c (hc:0≤c) (v:S.resolution.smooth),S.cut c (A v:H)=(A (r.core hc v):H))
include hA in
theorem originalRNPhysicalBandAction851 (k:ℕ) (v:S.resolution.smooth):
    S.resolution.band k (A v:H)=(A (originalRNPhysicalBandCore851 S k v):H):=by
  rw [originalRNPhysicalBandCut851]
  by_cases hk:k=0
  · subst k
    simp only [if_true]
    rw [hA 1 (by norm_num)]
    congr 2
    apply Subtype.ext
    change S.cut 1 (v:H)=S.resolution.band 0 v
    rw [originalRNPhysicalBandCut851,if_pos rfl]
  · rw [if_neg hk,ContinuousLinearMap.sub_apply,hA _ (by positivity),hA _ (by positivity)]
    rw [←Submodule.coe_sub,←map_sub]
    congr 2
    apply Subtype.ext
    change S.cut ((k:ℝ)+1) (v:H)-S.cut (k:ℝ) (v:H)=S.resolution.band k v
    rw [originalRNPhysicalBandCut851,if_neg hk,ContinuousLinearMap.sub_apply]
include r in
theorem originalRNPhysicalQBandAction851 (i:Fin 2)(k:ℕ)(v:S.resolution.smooth):
    S.resolution.band k (G.Q i v:H)=(G.Q i (originalRNPhysicalBandCore851 S k v):H):=
  originalRNPhysicalBandAction851 S G r (G.Q i) (fun _ hc v=>actualPresectorQ_cut S G r i hc v) k v
include r in
theorem originalRNPhysicalBarBandAction851 (i:Fin 2)(k:ℕ)(v:S.resolution.smooth):
    S.resolution.band k (G.bar i v:H)=(G.bar i (originalRNPhysicalBandCore851 S k v):H):=
  originalRNPhysicalBandAction851 S G r (G.bar i) (fun _ hc v=>actualPresectorBar_cut S G r i hc v) k v
def originalRNPhysicalQCol851 (i:Fin 2) (k:ℕ):H→L[ℂ]H:=
    G.cutQ r (show 0≤(k:ℝ)+1 by positivity) i * S.resolution.band k
def originalRNPhysicalBarCol851 (i:Fin 2)(k:ℕ):H→L[ℂ]H:=
    G.cutBar r (show 0≤(k:ℝ)+1 by positivity) i * S.resolution.band k
theorem originalRNPhysicalQCol_read851 (i:Fin 2) (k:ℕ) (v:H):
    originalRNPhysicalQCol851 S G r i k v=(G.Q i (originalRNPhysicalBandCore851 S k v):H):=by
  change (G.Q i (r.core (show 0≤(k:ℝ)+1 by positivity) (S.resolution.band k v)):H)=_
  congr 2
  apply Subtype.ext
  exact congrArg (fun E:H→L[ℂ]H=>E v) (originalRNPhysicalBandCutSupport851 S k)
theorem originalRNPhysicalBarCol_read851 (i:Fin 2) (k:ℕ) (v:H):
    originalRNPhysicalBarCol851 S G r i k v=(G.bar i (originalRNPhysicalBandCore851 S k v):H):=by
  change (G.bar i (r.core (show 0≤(k:ℝ)+1 by positivity) (S.resolution.band k v)):H)=_
  congr 2
  apply Subtype.ext
  exact congrArg (fun E:H→L[ℂ]H=>E v) (originalRNPhysicalBandCutSupport851 S k)
#print axioms originalRNPhysicalBandCut851
#print axioms originalRNPhysicalBandCutSupport851
#print axioms originalRNPhysicalQBandAction851
#print axioms originalRNPhysicalBarBandAction851
#print axioms originalRNPhysicalQCol_read851
#print axioms originalRNPhysicalBarCol_read851
end
end XuGap
