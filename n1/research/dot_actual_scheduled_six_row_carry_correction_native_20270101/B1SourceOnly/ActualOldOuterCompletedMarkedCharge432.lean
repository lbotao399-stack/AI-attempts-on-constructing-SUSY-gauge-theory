import ActualOldExternalMarkedBankCharge432
import ActualChronologicalConnectedFullBank432

/-! Actual full outer-completed coefficient vectors, literal marked
activity bank, ordered Ursell tuples and flagged omitted correction.
Charge follows through the SAME reference coefficient integral and
true external subset convolution, retaining all original flags,
numbered repetitions, multiplicity factorials and nonlinear threshold. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {E O:Type}[Fintype E][LinearOrder E][Fintype O][LinearOrder O]
local notation "Ext"=>CoeffExt (Out:=O)
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=O)

theorem actualOldCoefficientIntegralCharge432 {Z:Type*}[MeasurableSpace Z]
    (μ:Measure Z)(ch:O→ZMod 4)(q:ZMod 4)(V:Z→Ext)
    (hV:∀z,actualOldExteriorCharge432 ch q (V z)):
    actualOldExteriorCharge432 ch q (actualCoefficientIntegral μ V):=by
  intro out hn
  by_contra hbad
  apply hn
  rw [actualCoefficientIntegral_read]
  have he:∀z,actualOutputCoefficient out (V z)=0:=by
    intro z
    by_contra hz
    exact hbad (hV z out hz)
  simp [he]

theorem actualOldChronologicalGaussianVectorCharge432 {ι:Type*}[Fintype ι][DecidableEq ι]
    (Q:Matrix ι ι ℝ)(β:ℂ)(ch:O→ZMod 4)(q:ZMod 4)(V:(ι→ℝ)→Ext)
    (hV:∀z,actualOldExteriorCharge432 ch q (V z)):
    actualOldExteriorCharge432 ch q (actualChronologicalGaussianVector Q β V):=
  actualOldCoefficientIntegralCharge432 volume ch q _
    (fun z=>actualOldExteriorChargeSmul432 ch q _ _ (hV z))

theorem actualOldFullBankUnitGrade432 (q:E→ZMod 4)(ch:O→ZMod 4):
    actualOldMarkedBankGrade432 q ch (actualFullBankUnit (ExtLabel:=E)(Out:=O)):=by
  intro I
  by_cases h:I=∅
  · subst I
    simpa [actualFullBankUnit] using actualOldExteriorChargeOne432 ch
  · simp only [actualFullBankUnit,h,if_false]
    exact actualOldExteriorChargeZero432 ch _

theorem actualOldFullBankOrderedGrade432 (odd:E→Bool)(q:E→ZMod 4)(ch:O→ZMod 4)(L:List Bank)
    (h:∀F∈L,actualOldMarkedBankGrade432 q ch F):
    actualOldMarkedBankGrade432 q ch (actualFullBankOrderedProd odd L):=by
  induction L with
  | nil=>exact actualOldFullBankUnitGrade432 q ch
  | cons F fs ih=>
    exact actualOldMarkedBankProductGrade432 odd q ch F _ (h F (by simp))
      (ih (fun G hg=>h G (by simp [hg])))

variable {Site Label:Type}[DecidableEq Site][Fintype Label][DecidableEq Label]
variable (q:E→ZMod 4)(ch:O→ZMod 4)
variable (Γ:Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=E)(Out:=O))

theorem actualOldFullActivityBankGrade432(l:Label)
    (h:actualOldExteriorCharge432 ch (∑i∈(Γ l).labels,q i) (Γ l).value):
    actualOldMarkedBankGrade432 q ch (Γ l).bank:=by
  intro I
  unfold ActualIntegratedFullActivity.bank
  by_cases he:I=(Γ l).labels
  · simpa [he] using h
  · rw [if_neg he]
    exact actualOldExteriorChargeZero432 ch _

variable (hΓ:∀l,actualOldExteriorCharge432 ch (∑i∈(Γ l).labels,q i) (Γ l).value)

theorem actualOldFullRegularTupleGrade432 (odd:E→Bool){H:ℕ}(a:ActualFullRegularTuple Γ H):
    actualOldMarkedBankGrade432 q ch (actualFullRegularTupleBank Γ odd a):=by
  unfold actualFullRegularTupleBank
  split
  · exact fun I=>actualOldExteriorChargeZero432 ch _
  · apply actualOldMarkedBankScalarGrade432 q ch
    apply actualOldFullBankOrderedGrade432 odd q ch
    intro F hF
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hF
    rw [←hi]
    exact actualOldFullActivityBankGrade432 q ch Γ _ (hΓ _)

theorem actualOldFullCorrectionCopyGrade432 (F:Finset Label)(odd:E→Bool){H:ℕ}
    (a:actualFullOmittedRegular Γ F (H:=H)):
    actualOldMarkedBankGrade432 q ch (actualFullCorrectionCopy Γ F odd a):=by
  intro I
  unfold actualFullCorrectionCopy
  rw [←neg_one_smul ℂ]
  exact actualOldExteriorChargeSmul432 ch _ _ _
    (actualOldFullRegularTupleGrade432 q ch Γ hΓ odd a.1 I)

theorem actualOldFullRestoredPackingGrade432(F:Finset Label)(odd:E→Bool){H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):
    actualOldMarkedBankGrade432 q ch (actualFullRestoredPackingBank Γ F odd mult):=by
  classical
  unfold actualFullRestoredPackingBank
  apply actualOldMarkedBankScalarGrade432 q ch
  apply actualOldFullBankOrderedGrade432 odd q ch
  intro B hB
  rcases List.mem_append.mp hB with hFlag|hCorr
  · obtain ⟨l,_,rfl⟩:=List.mem_map.mp hFlag
    exact actualOldFullActivityBankGrade432 q ch Γ l (hΓ l)
  · obtain ⟨L,hL,hBL⟩:=List.mem_flatten.mp hCorr
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hL
    have he:=List.eq_of_mem_replicate hBL
    rw [he]
    exact actualOldFullCorrectionCopyGrade432 q ch Γ hΓ F odd _

theorem actualOldFullNonlinearRegularGrade432(odd:E→Bool){H:ℕ}
    (a:ActualFullRegularTuple Γ H):
    actualOldMarkedBankGrade432 q ch (actualFullNonlinearRegular Γ odd a):=by
  unfold actualFullNonlinearRegular
  split
  · exact actualOldFullRegularTupleGrade432 q ch Γ hΓ odd a
  · exact fun I=>actualOldExteriorChargeZero432 ch _

theorem actualOldFullNonlinearRestoredGrade432(F:Finset Label)(odd:E→Bool){H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):
    actualOldMarkedBankGrade432 q ch (actualFullNonlinearRestored Γ F odd mult):=by
  unfold actualFullNonlinearRestored
  split
  · exact actualOldFullRestoredPackingGrade432 q ch Γ hΓ F odd mult
  · exact fun I=>actualOldExteriorChargeZero432 ch _

end
end Step17Source.Occupied.Marked
