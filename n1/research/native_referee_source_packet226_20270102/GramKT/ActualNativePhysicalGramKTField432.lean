import ActualNativePhysicalAFAGFieldAt432
import ActualNativeJetBudgetTriple432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m
local notation "C" => ActualOldNativeSpinCompression432 n m

variable (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)(P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)(H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
variable (sF:ActualNativePathField432 S X)(pF:ActualNativePathField432 P X)(bF:ActualNativePathField432 B X)(hF:ActualNativePathField432 H X)
variable (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)(bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)

/-- True original RF/RG Gram product on the complete literal signed
paths, actual shared S and B, no new numerical inverse. -/
def actualNativeColorGramField432(z:ℂ):ActualNativePathField432 (actualOldNativeColorGram432 S P B H z) X:=
  let RF:=actualNativePathFieldMul432 _ _ (actualNativeAFField432 S sF z) bF
  let RFsharp:=actualNativePathFieldAdj432 _ (actualNativePathFieldMul432 _ _ (actualNativeAFField432 S sF (star z)) bF)
  let RG:=actualNativeAGField432 S sF z
  let RGsharp:=actualNativePathFieldAdj432 _ (actualNativeAGField432 S sF (star z))
  let Hc:=actualNativePathFieldAdd432 _ _ actualNativeIdentityPathField432 (actualNativePathFieldScale432 H hF (-1))
  actualNativePathFieldAdd432 _ _ (actualNativePathFieldMul432 _ _ (actualNativePathFieldMul432 _ _ RF pF) RFsharp)
    (actualNativePathFieldMul432 _ _ (actualNativePathFieldMul432 _ _ RG Hc) RGsharp)

def actualNativeColorGramEnvelope432(z:ℂ):ActualNativeCommonPathJetEnvelope432 (actualOldNativeColorGram432 S P B H z):=
  let RF:=actualNativePathCommonJetMul432 _ _ (actualNativeAFEnvelope432 S sE z) bE
  let RFsharp:=actualNativePathCommonJetAdj432 _ (actualNativePathCommonJetMul432 _ _ (actualNativeAFEnvelope432 S sE (star z)) bE)
  let RG:=actualNativeAGEnvelope432 S sE z
  let RGsharp:=actualNativePathCommonJetAdj432 _ (actualNativeAGEnvelope432 S sE (star z))
  let Hc:=actualNativePathCommonJetAdd432 _ _ actualNativePathOneEnvelope432 (actualNativePathCommonJetScale432 H hE (-1))
  actualNativePathCommonJetAdd432 _ _ (actualNativePathCommonJetMul432 _ _ (actualNativePathCommonJetMul432 _ _ RF pE) RFsharp)
    (actualNativePathCommonJetMul432 _ _ (actualNativePathCommonJetMul432 _ _ RG Hc) RGsharp)

theorem actualNativeColorGramFieldBound432(z:ℂ)(s:Set X)
    (hs:ActualNativeCommonFieldJetBound432 S sF sE s)(hp:ActualNativeCommonFieldJetBound432 P pF pE s)
    (hb:ActualNativeCommonFieldJetBound432 B bF bE s)(hh:ActualNativeCommonFieldJetBound432 H hF hE s):
    ActualNativeCommonFieldJetBound432 (actualOldNativeColorGram432 S P B H z)
      (actualNativeColorGramField432 S P B H sF pF bF hF z) (actualNativeColorGramEnvelope432 S P B H sE pE bE hE z) s:=by
  let hRF:=(actualNativeAFFieldBound432 S sF sE s z hs).mul hb
  let hRFsharp:=((actualNativeAFFieldBound432 S sF sE s (star z) hs).mul hb).adj
  let hRG:=actualNativeAGFieldBound432 S sF sE s z hs
  let hRGsharp:=(actualNativeAGFieldBound432 S sF sE s (star z) hs).adj
  let hHc:=(actualNativeIdentityPathFieldBound432 (I:=ActualOldNativeSpinSite432 m) (Read:=Read) s).add (hh.scale (-1))
  exact ((hRF.mul hp).mul hRFsharp).add ((hRG.mul hHc).mul hRGsharp)

theorem actualNativeColorGramFieldAt432(z:ℂ)(x:X):
    actualNativePathFieldAt432 (actualOldNativeColorGram432 S P B H z) (actualNativeColorGramField432 S P B H sF pF bF hF z) x=
      actualOldNativeColorGram432 (actualNativePathFieldAt432 S sF x) (actualNativePathFieldAt432 P pF x)
        (actualNativePathFieldAt432 B bF x) (actualNativePathFieldAt432 H hF x) z:=by
  unfold actualNativeColorGramField432 actualOldNativeColorGram432
  dsimp only
  simp only [actualNativePathFieldAtAdd432,actualNativePathFieldAtMul432,actualNativePathFieldAtAdj432,actualNativeAFFieldAt432,
    actualNativeAGFieldAt432,actualNativePathFieldAtScale432,actualNativeIdentityPathFieldAt432]

variable (Zinv:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read)(zF:ActualNativePathField432 Zinv X)(zE:ActualNativeCommonPathJetEnvelope432 Zinv)

def actualNativeColorKTField432(z:ℂ):ActualNativePathField432 (actualOldNativeColorKT432 S P B H Zinv z) X:=
  let Ff:=actualNativePathFieldMul432 _ _ (actualNativePathFieldMul432 _ _ pF
    (actualNativePathFieldAdj432 _ (actualNativePathFieldMul432 _ _ (actualNativeAFField432 S sF (star z)) bF))) zF
  let Gf:=actualNativePathFieldMul432 _ _ (actualNativePathFieldMul432 _ _
    (actualNativePathFieldAdd432 _ _ actualNativeIdentityPathField432 (actualNativePathFieldScale432 H hF (-1)))
    (actualNativePathFieldAdj432 _ (actualNativeAGField432 S sF (star z)))) zF
  actualNativePathFieldRow432 _ _ Ff Gf

def actualNativeColorKTEnvelope432(z:ℂ):ActualNativeCommonPathJetEnvelope432 (actualOldNativeColorKT432 S P B H Zinv z):=
  let Ff:=actualNativePathCommonJetMul432 _ _ (actualNativePathCommonJetMul432 _ _ pE
    (actualNativePathCommonJetAdj432 _ (actualNativePathCommonJetMul432 _ _ (actualNativeAFEnvelope432 S sE (star z)) bE))) zE
  let Gf:=actualNativePathCommonJetMul432 _ _ (actualNativePathCommonJetMul432 _ _
    (actualNativePathCommonJetAdd432 _ _ actualNativePathOneEnvelope432 (actualNativePathCommonJetScale432 H hE (-1)))
    (actualNativePathCommonJetAdj432 _ (actualNativeAGEnvelope432 S sE (star z)))) zE
  actualNativePathCommonJetRow432 _ _ Ff Gf

theorem actualNativeColorKTFieldBound432(z:ℂ)(s:Set X)
    (hs:ActualNativeCommonFieldJetBound432 S sF sE s)(hp:ActualNativeCommonFieldJetBound432 P pF pE s)
    (hb:ActualNativeCommonFieldJetBound432 B bF bE s)(hh:ActualNativeCommonFieldJetBound432 H hF hE s)
    (hz:ActualNativeCommonFieldJetBound432 Zinv zF zE s):
    ActualNativeCommonFieldJetBound432 (actualOldNativeColorKT432 S P B H Zinv z)
      (actualNativeColorKTField432 S P B H sF pF bF hF Zinv zF z) (actualNativeColorKTEnvelope432 S P B H sE pE bE hE Zinv zE z) s:=by
  let hRFsharp:=((actualNativeAFFieldBound432 S sF sE s (star z) hs).mul hb).adj
  let hRGsharp:=(actualNativeAGFieldBound432 S sF sE s (star z) hs).adj
  let hHc:=(actualNativeIdentityPathFieldBound432 (I:=ActualOldNativeSpinSite432 m) (Read:=Read) s).add (hh.scale (-1))
  exact ((hp.mul hRFsharp).mul hz).row ((hHc.mul hRGsharp).mul hz)

theorem actualNativeColorKTFieldAt432(z:ℂ)(x:X):
    actualNativePathFieldAt432 (actualOldNativeColorKT432 S P B H Zinv z) (actualNativeColorKTField432 S P B H sF pF bF hF Zinv zF z) x=
      actualOldNativeColorKT432 (actualNativePathFieldAt432 S sF x) (actualNativePathFieldAt432 P pF x)
        (actualNativePathFieldAt432 B bF x) (actualNativePathFieldAt432 H hF x) (actualNativePathFieldAt432 Zinv zF x) z:=by
  unfold actualNativeColorKTField432 actualOldNativeColorKT432
  dsimp only
  simp only [actualNativePathFieldAtRow432,actualNativePathFieldAtMul432,actualNativePathFieldAtAdj432,
    actualNativeAFFieldAt432,actualNativePathFieldAtAdd432,actualNativeIdentityPathFieldAt432,actualNativePathFieldAtScale432,actualNativeAGFieldAt432]
#print axioms actualNativeColorGramFieldBound432
#print axioms actualNativeColorGramFieldAt432
#print axioms actualNativeColorKTFieldBound432
#print axioms actualNativeColorKTFieldAt432
end
end Step17Source.Occupied.Marked
