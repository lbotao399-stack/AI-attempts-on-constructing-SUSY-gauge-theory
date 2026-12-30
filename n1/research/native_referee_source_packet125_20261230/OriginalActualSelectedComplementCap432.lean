import OriginalActualRosterHeightCap432
import Mathlib.Data.Fintype.EquivFin

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv U08Rect
noncomputable section
variable {r n:ℕ}

/-- Choose only a parameterization of the selected actual labels. The
Finset of physical labels is not changed or replaced with another mask. -/
def actualLabelEmbedding (S:Finset (Fin (r*2)))(h:S.card=r):Fin r↪Fin (r*2):=
  (S.equivFinOfCardEq h).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem actualLabelEmbedding_image (S:Finset (Fin (r*2)))(h:S.card=r):
    Finset.univ.image (actualLabelEmbedding S h)=S:=by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
    exact ((S.equivFinOfCardEq h).symm j).property
  · intro hi
    exact Finset.mem_image.mpr ⟨S.equivFinOfCardEq h ⟨i,hi⟩,Finset.mem_univ _,by
      change ((S.equivFinOfCardEq h).symm ((S.equivFinOfCardEq h) ⟨i,hi⟩)).val=i
      simp⟩

def actualSelectedPhysicalGram (U:Matrix (Fin (r*2)) (PIndex n) ℂ)(w:Fin n→ℝ)
    (S:Finset (Fin (r*2))):ℝ:=
  if h:S.card=r then (pairedPf (weightedGram (selectedLabelAdjoint U (actualLabelEmbedding S h)) w*Jstd r)).re else 0

theorem actualLabelSumIsWeightedGram (U:Matrix (Fin (r*2)) (PIndex n) ℂ)
    (w:Fin n→ℝ)(hw:∀i,0≤w i)(S:Finset (Fin (r*2))):
    (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,
         actualPhysicalLabelD (actualScalePhysicalRows U w) A S)=actualSelectedPhysicalGram U w S:=by
  classical
  unfold actualSelectedPhysicalGram
  by_cases h:S.card=r
  · rw [dif_pos h]
    have he:=actualLabelEmbedding_image S h
    have hh:=actualWeightedSelectedLabelModeSum U (actualLabelEmbedding S h) w hw
    simp only [he] at hh
    exact hh
  · rw [dif_neg h]
    exact Finset.sum_eq_zero (fun A _=>actualPhysicalLabelD_card _ A S h)

theorem actualSelectedPhysicalGram_nonneg (U:Matrix (Fin (r*2)) (PIndex n) ℂ)
    (w:Fin n→ℝ)(hw:∀i,0≤w i)(S:Finset (Fin (r*2))):0≤actualSelectedPhysicalGram U w S:=by
  rw [←actualLabelSumIsWeightedGram U w hw S]
  exact Finset.sum_nonneg (fun A _=>actualPhysicalLabelD_nonneg _ A S)

/-- The exact selected same physical row Gram, with no division even when
its unweighted or squared-weight counterpart vanishes. -/
theorem actualSelectedPhysicalGram_interpol (U:Matrix (Fin (r*2)) (PIndex n) ℂ)
    (w:Fin n→ℝ)(S:Finset (Fin (r*2))):
    actualSelectedPhysicalGram U w S^2 ≤ actualSelectedPhysicalGram U (fun _=>1) S *
      actualSelectedPhysicalGram U (fun j=>w j^2) S:=by
  classical
  unfold actualSelectedPhysicalGram
  by_cases h:S.card=r
  · simp only [h,dif_pos]
    exact actualWeightedSelectedLabelInterpolation U (actualLabelEmbedding S h) w
  · simp [h]

theorem actualSelectedPhysicalGram_sqrt_interpol (U:Matrix (Fin (r*2)) (PIndex n) ℂ)
    (w:Fin n→ℝ)(hw:∀i,0≤w i)(S:Finset (Fin (r*2))):
    Real.sqrt (actualSelectedPhysicalGram U w S) ≤
    Real.sqrt (Real.sqrt (actualSelectedPhysicalGram U (fun _=>1) S*
      actualSelectedPhysicalGram U (fun j=>w j^2) S)):=by
  have h:=actualSelectedPhysicalGram_interpol U w S
  have hs:=Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (actualSelectedPhysicalGram_nonneg U w hw S)] at hs
  exact Real.sqrt_le_sqrt hs

/-- The literal original retained group coefficient hCap source, now
expressed entirely in complete selected physical Gram moments. -/
theorem actualPhysicalGroupedSelectedComplement {σ:Type*}[DecidableEq σ](h:Fin n→σ)
    (w:Fin n→ℂ)(B:Matrix (PIndex n) (PIndex r) ℂ)(e:PIndex r≃Fin (r*2)):
    ((actualKeys (ι:=Fin r) (κ:=Fin n)).image (pairedHeightKey h)).sum
       (fun α=>‖((actualKeys (ι:=Fin r) (κ:=Fin n)).filter (fun A=>pairedHeightKey h A=α)).sum (modeCoeff w B)‖) ≤
      Real.sqrt ((r*2).factorial:ℝ)*
      ∑ S:Finset (Fin (r*2)),
        Real.sqrt (actualSelectedPhysicalGram (physicalSpectralRows B e) (fun j=>‖w j‖) S)*
        Real.sqrt (actualSelectedPhysicalGram (physicalSpectralRows B e) (fun j=>‖w j‖) (Finset.univ\S)):=by
  have hh:=actualPhysicalGroupedHeightCap h w B e
  simp_rw [actualLabelSumIsWeightedGram (physicalSpectralRows B e) (fun j=>‖w j‖) (fun j=>norm_nonneg _)] at hh
  exact hh

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.actualLabelEmbedding_image
#print axioms OriginalActualPairedGram432.actualLabelSumIsWeightedGram
#print axioms OriginalActualPairedGram432.actualSelectedPhysicalGram_interpol
#print axioms OriginalActualPairedGram432.actualSelectedPhysicalGram_sqrt_interpol
#print axioms OriginalActualPairedGram432.actualPhysicalGroupedSelectedComplement

namespace ActualU08RosterHeightCap432
open scoped BigOperators Matrix
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect OriginalActualPairedGram432
noncomputable section
variable {Ω:Type*}[MeasurableSpace Ω]{n:ℕ}[NeZero n]{k r:ℕ}{σ:Type*}[DecidableEq σ]

/-- This is the actual hCap finite algebra before the original same-law
positive marked source integrals. Only the real original density appears,
and each selected Gram uses one common signed raw source family. -/
theorem actualPickedSelectedComplement (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ)
    (e:PIndex r≃Fin (r*2))
    (hVac:0 ≤ gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re):
    actualPickedHeightDensity R β m S rows ω t ≤
      (gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re) *
      (Real.sqrt ((r*2).factorial:ℝ)*
       ∑ L:Finset (Fin (r*2)),
        Real.sqrt (actualSelectedPhysicalGram (physicalSpectralRows (pickedSpectralMatrix R m S rows ω t) e) (fun j=>‖S.weight ω j‖) L)*
        Real.sqrt (actualSelectedPhysicalGram (physicalSpectralRows (pickedSpectralMatrix R m S rows ω t) e) (fun j=>‖S.weight ω j‖) (Finset.univ\L))) :=by
  unfold actualPickedHeightDensity
  exact mul_le_mul_of_nonneg_left
    (actualPhysicalGroupedSelectedComplement (S.tag ω) (S.weight ω) (pickedSpectralMatrix R m S rows ω t) e) hVac

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPickedSelectedComplement
