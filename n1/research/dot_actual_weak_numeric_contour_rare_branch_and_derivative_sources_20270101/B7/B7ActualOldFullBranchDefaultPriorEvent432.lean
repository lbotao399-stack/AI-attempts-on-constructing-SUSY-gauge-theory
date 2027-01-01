import B7ActualOldChosenProvenanceRareZero432
import ActualOldRareBranchGaussianInjection432
import B7ActualOldProvenanceBranchScalarEq12p9Price432
import B7ActualOldGammaOptionalScalarPartition432

/-! Same actual current default product and distinct
inherited E companion branch event. Nonzero actual
nonratio Base implies every selected default representative
amplitude is nonzero (because each is one true factor).
Prior branch support is given by actual chosen oldE zero
lemma. Union the designated physical events for positive
Eq12.9 only. Actual original current/prior profiles are
not multiplied a second time. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR O E:Type}[Fintype I][DecidableEq I][Fintype RR]
  [DecidableEq O][Fintype E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (nonratio rareDefault:Finset O)(hDefaultSub:rareDefault⊆nonratio)
variable (Rdefault:ActualOldRareSelectedRead432 A (O:=rareDefault))
variable (Rcopy:ActualOldRareSelectedRead432 A (O:=E))
variable (χrare:Link N.val→ℝ→ℝ)
variable (v:O→(Used→ℝ)→ℂ)
variable (original:O→(Used→ℝ)→ℂ)
variable (extra:(Used→ℝ)→ℂ)
variable (hDefaultValue:∀(o:rareDefault) z,v o.val z=
  (actualOldRareChosenVariant432 A Rdefault χrare z o:ℂ)*original o.val z)
local notation "Base" z=>(∏o∈nonratio,v o z)*extra z

theorem actualOldActualNonratioBaseDefaultNonzero432(z:Used→ℝ)(hB:Base z≠0):
    ∀o:rareDefault,actualOldRareChosenVariant432 A Rdefault χrare z o≠0:=by
  intro o hz
  have h0:v o.val z=0:=by rw [hDefaultValue o z,hz];simp
  have hprod:(∏o∈nonratio,v o z)=0:=
    Finset.prod_eq_zero (hDefaultSub o.property) h0
  exact hB (by rw [hprod,zero_mul])

variable (threshold:ℝ)
variable (hPlateauR:∀z:Used→ℝ,∀o:rareDefault,∀e∈Rdefault.args o,
  actualOldOccupiedUsedNoiseRadius432 A z e<threshold→actualOldRareProfile432 A χrare z e=1)
def actualOldPriorBranchLiveEvent432(z:Used→ℝ):Prop:=
  ∀o:E,threshold≤actualOldOccupiedUsedNoiseRadius432 A z (actualOldRareChosenPhysical432 Rcopy o)

/-- True branch's prior-only support and the common Base's
nonzero support imply the joint physical link-tail event.
This is the precise hrare premise used with the proof-only
branch restriction in Eq12.9. -/
theorem actualOldFullBranchEventOfLiveBase432(z:Used→ℝ)
    (hLive:actualOldPriorBranchLiveEvent432 A Rcopy threshold z)(hB:Base z≠0):
    actualOldRareBranchEvent432 A Rdefault Rcopy threshold z:=by
  apply (actualOldRareBranchEvent_iff432 A Rdefault Rcopy threshold z).mpr
  refine ⟨?_,hLive⟩
  intro o
  by_contra! hn
  exact actualOldActualNonratioBaseDefaultNonzero432 A nonratio rareDefault hDefaultSub
    Rdefault χrare v original extra hDefaultValue z hB o
      (actualOldRareChosenVariantZero432 A Rdefault χrare z o threshold (hPlateauR z o) hn)

/-- If one selected designated event link has no actual
active color coordinate the branch scalar restricted by
the prior event is literally zero. This is before selecting
the alternative all-active Gaussian injection. -/
theorem actualOldFullBranchInactiveBaseZero432
    (ht:0<threshold)(hne:¬actualOldRareBranchAllActive432 A Rdefault Rcopy)
    (z:Used→ℝ)(hLive:actualOldPriorBranchLiveEvent432 A Rcopy threshold z):
    Base z=0:=by
  by_contra hb
  exact actualOldRareBranchInactiveEventEmpty432 A Rdefault Rcopy threshold ht hne z
    (actualOldFullBranchEventOfLiveBase432 A nonratio rareDefault hDefaultSub Rdefault Rcopy
      χrare v original extra hDefaultValue threshold hPlateauR z hLive hb)

variable (hAllColor:∀e:Link N.val,(∃i:I,(A.w.loc i).1=e)→
  ∀c:Fin 3,∃i:I,A.w.loc i=(e,c))
variable (hActive:actualOldRareBranchAllActive432 A Rdefault Rcopy)
local notation "F"=>actualOldRareBranchEventUnion432 A Rdefault Rcopy
local notation "emb"=>actualOldRareBranchFullColorInjection432 A Rdefault Rcopy hAllColor hActive

theorem actualOldFullBranchEq12p9EventReceipt432(ht:0≤threshold)(z:Used→ℝ)
    (hLive:actualOldPriorBranchLiveEvent432 A Rcopy threshold z)(hB:Base z≠0):
    ∀e:F,threshold^2≤∑c:Fin 3,(z (emb (e,c)))^2:=
  (actualOldRareBranchEqOriginalGaussianEvent432 A Rdefault Rcopy hAllColor hActive threshold ht z).mp
    (actualOldFullBranchEventOfLiveBase432 A nonratio rareDefault hDefaultSub Rdefault Rcopy
      χrare v original extra hDefaultValue threshold hPlateauR z hLive hB)

end
end Step17Source.Occupied.Marked
