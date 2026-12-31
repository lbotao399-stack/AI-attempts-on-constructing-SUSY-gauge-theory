import Step05ActualFirstRawMIDTaggedPredictor432
import ActualPhysicalRowMatrixRegistration432
import ActualOldReverseLikelihoodOwnerRoster432

/-! Actual first same raw moving U numerical input and H1
likelihood, both using literal hard MID product, same true tags
and actual original finite geometry. Actual Ubar is the existing
true compound copy (no refit); physical source shape fixed. -/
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

theorem actualFirstRawTaggedLikelihoodBound432 (U:Paper.GaugeField(N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)
    (hne:∀y,¬rawSiteOK432 G (actualFirstRawMIDConfig432 N cutN U) y→
      ∃t,rawSiteEligible432 G (actualFirstRawMIDConfig432 N cutN U) y t)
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
    exact actualOldReverseLikelihoodValue_bound432 J
      (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
      (fun (_:Unit)=>rawBondOK432 G) G.decode ()
      (actualFirstRawMIDConfig432 N cutN U) a b hne (y,none)
  | connector y i=>
    exact actualOldReverseLikelihoodValue_bound432 J
      (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
      (fun (_:Unit)=>rawBondOK432 G) G.decode ()
      (actualFirstRawMIDConfig432 N cutN U) a b hne (y,some i)

def actualFirstRawTaggedInput432
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Paper.GaugeField M)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ):
    Input (n:=(N*2).val)(m:=M.val)(F:=RegisteredFace(N*2).val)
      (B:=RegisteredBond M.val)(C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M):=
  registeredFirstInput N M h s step v cutFine cutN
    (sourceConfig (N*2) cutFine U) (sourceConfig (N*2) cutFine Ubar)
    (sourceConfig M cutOut W) (NumQ U a b hδ) R

theorem actualFirstRawTaggedInputQ432
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Paper.GaugeField M)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ):
    (actualFirstRawTaggedInput432 N M L J cutN cutFine cutOut T hL hNM
      axialDecode member decode δF δQ Cn h s step v U Ubar W a b hδ R).Q=NumQ U a b hδ:=rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedLikelihoodBound432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedInputQ432
