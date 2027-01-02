import Step05ActualFirstRawTaggedNumericalInput432
import ActualOldReverseLikelihoodNoGlobalEligibility432

/-! Scope: literal first true raw H1 value, no global eligibility
normalization prerequisite for its upper bound. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)(L J:ℕ)(cutN:Paper.Lattice N)(cutFine:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM
  axialDecode member decode δF δQ Cn
local notation "NumQ" => actualFirstRawTaggedNoise432 N M L J cutN T hL hNM
  axialDecode member decode δF δQ Cn
local notation "Lik" => actualFirstRawTaggedLikelihood432 N M L J cutN T hL hNM
  axialDecode member decode δF δQ Cn

theorem actualFirstRawTaggedLikelihoodNoGlobalEligibility432 (U:Paper.GaugeField(N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)
    (q:ActualReferenceTag M):
    0≤Lik U a b q ∧ Lik U a b q≤Real.exp
      ((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)):=by
  cases q with
  | tree y=>
    simp only [actualFirstRawTaggedLikelihood432]
    exact ⟨by norm_num,by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)⟩
  | frame y=>
    exact actualOldReverseLikelihoodValueNoGlobalEligibility432 J
      (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
      (fun (_:Unit)=>rawBondOK432 G) G.decode ()
      (actualFirstRawMIDConfig432 N cutN U) a b (y,none)
  | connector y i=>
    exact actualOldReverseLikelihoodValueNoGlobalEligibility432 J
      (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
      (fun (_:Unit)=>rawBondOK432 G) G.decode ()
      (actualFirstRawMIDConfig432 N cutN U) a b (y,some i)

end Step17Source.Occupied.HardTwo
