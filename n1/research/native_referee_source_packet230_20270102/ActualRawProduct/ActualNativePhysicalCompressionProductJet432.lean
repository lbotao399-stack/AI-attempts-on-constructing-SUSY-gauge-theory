import ActualNativePhysicalCompressionInverseJet432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
variable {n m:ℕ}[NeZero n][NeZero m]{Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "Fine" => ActualOldNativeSpinSite432 n
local notation "Coarse" => ActualOldNativeSpinSite432 m
local notation "Comp" => ActualOldNativeSpinCompression432 n m
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

/-- Literal actual raw compression product (Gram−ζ)A before grouped
flat subtraction. The same physical A corrector is retained. -/
def actualNativeCompressionProductField432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (A:ActualCountableColorPath Comp Comp Read)(z ζ:ℂ)
    (sF:ActualNativePathField432 S X)(pF:ActualNativePathField432 P X)
    (bF:ActualNativePathField432 B X)(hF:ActualNativePathField432 H X)(aF:ActualNativePathField432 A X):
    ActualNativePathField432 (actualOldNativeCompressionProduct432 S P B H z ζ A) X:=
  actualNativePathFieldMul432 _ A (actualNativePathFieldAdd432 _ _
    (actualNativeColorGramField432 S P B H sF pF bF hF z)
    (actualNativePathFieldScale432 _ actualNativeIdentityPathField432 (-ζ))) aF

def actualNativeCompressionProductEnvelope432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (A:ActualCountableColorPath Comp Comp Read)(z ζ:ℂ)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)
    (bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)(aE:ActualNativeCommonPathJetEnvelope432 A):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeCompressionProduct432 S P B H z ζ A):=
  actualNativePathCommonJetMul432 _ A (actualNativePathCommonJetAdd432 _ _
    (actualNativeColorGramEnvelope432 S P B H sE pE bE hE z)
    (actualNativePathCommonJetScale432 _ actualNativePathOneEnvelope432 (-ζ))) aE

theorem actualNativeCompressionProductFieldBound432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (A:ActualCountableColorPath Comp Comp Read)(z ζ:ℂ)
    (sF:ActualNativePathField432 S X)(pF:ActualNativePathField432 P X)(bF:ActualNativePathField432 B X)
    (hF:ActualNativePathField432 H X)(aF:ActualNativePathField432 A X)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)
    (bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)
    (aE:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)
    (hs:ActualNativeCommonFieldJetBound432 S sF sE s)(hp:ActualNativeCommonFieldJetBound432 P pF pE s)
    (hb:ActualNativeCommonFieldJetBound432 B bF bE s)(hh:ActualNativeCommonFieldJetBound432 H hF hE s)
    (ha:ActualNativeCommonFieldJetBound432 A aF aE s):
    ActualNativeCommonFieldJetBound432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (actualNativeCompressionProductField432 S P B H A z ζ sF pF bF hF aF)
      (actualNativeCompressionProductEnvelope432 S P B H A z ζ sE pE bE hE aE) s:=
  ((actualNativeColorGramFieldBound432 S P B H sF pF bF hF sE pE bE hE z s hs hp hb hh).add
    ((actualNativeIdentityPathFieldBound432 (I:=Comp) (Read:=Read) s).scale (-ζ))).mul ha

theorem actualNativeCompressionProductFieldAt432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (A:ActualCountableColorPath Comp Comp Read)(z ζ:ℂ)
    (sF:ActualNativePathField432 S X)(pF:ActualNativePathField432 P X)(bF:ActualNativePathField432 B X)
    (hF:ActualNativePathField432 H X)(aF:ActualNativePathField432 A X)(x:X):
    actualNativePathFieldAt432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (actualNativeCompressionProductField432 S P B H A z ζ sF pF bF hF aF) x=
    actualOldNativeCompressionProduct432 (actualNativePathFieldAt432 S sF x) (actualNativePathFieldAt432 P pF x)
      (actualNativePathFieldAt432 B bF x) (actualNativePathFieldAt432 H hF x) z ζ (actualNativePathFieldAt432 A aF x):=by
  unfold actualNativeCompressionProductField432 actualOldNativeCompressionProduct432
  simp only [actualNativePathFieldAtMul432,actualNativePathFieldAtAdd432,actualNativeColorGramFieldAt432,
    actualNativePathFieldAtScale432,actualNativeIdentityPathFieldAt432]

def actualNativeCompressionProductJetBudget432(s p b h a:ActualNativeJetTriple432)(z ζ:ℂ):ActualNativeJetTriple432:=
  ((actualNativeColorGramJetBudget432 s p b h z).add (ActualNativeJetTriple432.one.scale (-ζ))).mul a

theorem actualNativeCompressionProductBudget432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (A:ActualCountableColorPath Comp Comp Read)(z ζ:ℂ)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)
    (bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)(aE:ActualNativeCommonPathJetEnvelope432 A)
    (st pt bt ht aT:ActualNativeJetTriple432)
    (hs:ActualNativePathJetBudgetTriple432 S sE st)(hp:ActualNativePathJetBudgetTriple432 P pE pt)
    (hb:ActualNativePathJetBudgetTriple432 B bE bt)(hh:ActualNativePathJetBudgetTriple432 H hE ht)
    (ha:ActualNativePathJetBudgetTriple432 A aE aT):
    ActualNativePathJetBudgetTriple432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (actualNativeCompressionProductEnvelope432 S P B H A z ζ sE pE bE hE aE)
      (actualNativeCompressionProductJetBudget432 st pt bt ht aT z ζ):=
  ((actualNativeColorGramBudget432 S P B H sE pE bE hE st pt bt ht z hs hp hb hh).add
    ((ActualNativePathJetBudgetTriple432.one (I:=Comp) (Read:=Read)).scale (-ζ))).mul ha
#print axioms actualNativeCompressionProductFieldBound432
#print axioms actualNativeCompressionProductFieldAt432
#print axioms actualNativeCompressionProductBudget432
end
end Step17Source.Occupied.Marked
