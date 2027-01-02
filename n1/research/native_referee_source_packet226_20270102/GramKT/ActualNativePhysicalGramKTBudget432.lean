import ActualNativePhysicalGramKTField432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m
local notation "C" => ActualOldNativeSpinCompression432 n m

namespace ActualNativePathJetBudgetTriple432

theorem AF {S:ActualCountableColorPath F G Read}{P:ActualNativeCommonPathJetEnvelope432 S}{a:ActualNativeJetTriple432}
    (h:ActualNativePathJetBudgetTriple432 S P a)(z:ℂ):
    ActualNativePathJetBudgetTriple432 (actualOldNativeColorAF432 S z) (actualNativeAFEnvelope432 S P z)
      (ActualNativeJetTriple432.one.add (a.scale (Complex.exp (z/2)))):=by
  have h':=actualNativeAFEnvelopeBudget432 S P z a.1 a.2.1 a.2.2 h.value h.first h.second
  exact ⟨h'.1,h'.2.1,h'.2.2⟩

theorem AG {S:ActualCountableColorPath F G Read}{P:ActualNativeCommonPathJetEnvelope432 S}{a:ActualNativeJetTriple432}
    (h:ActualNativePathJetBudgetTriple432 S P a)(z:ℂ):
    ActualNativePathJetBudgetTriple432 (actualOldNativeColorAG432 S z) (actualNativeAGEnvelope432 S P z)
      ((a.scale (Complex.exp (z/2))).add ActualNativeJetTriple432.one):=by
  have h':=actualNativeAGEnvelopeBudget432 S P z a.1 a.2.1 a.2.2 h.value h.first h.second
  exact ⟨h'.1,h'.2.1,h'.2.2⟩
end ActualNativePathJetBudgetTriple432

def actualNativeColorGramJetBudget432(s p b h:ActualNativeJetTriple432)(z:ℂ):ActualNativeJetTriple432:=
  let RF:=(ActualNativeJetTriple432.one.add (s.scale (Complex.exp (z/2)))).mul b
  let RFsharp:=(ActualNativeJetTriple432.one.add (s.scale (Complex.exp (star z/2)))).mul b
  let RG:=(s.scale (Complex.exp (z/2))).add ActualNativeJetTriple432.one
  let RGsharp:=(s.scale (Complex.exp (star z/2))).add ActualNativeJetTriple432.one
  let Hc:=ActualNativeJetTriple432.one.add (h.scale (-1))
  ((RF.mul p).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

theorem actualNativeColorGramBudget432(S:ActualCountableColorPath F G Read)(P B:ActualCountableColorPath F F Read)(H:ActualCountableColorPath G G Read)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)(bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)
    (s p b h:ActualNativeJetTriple432)(z:ℂ)
    (hs:ActualNativePathJetBudgetTriple432 S sE s)(hp:ActualNativePathJetBudgetTriple432 P pE p)
    (hb:ActualNativePathJetBudgetTriple432 B bE b)(hh:ActualNativePathJetBudgetTriple432 H hE h):
    ActualNativePathJetBudgetTriple432 (actualOldNativeColorGram432 S P B H z) (actualNativeColorGramEnvelope432 S P B H sE pE bE hE z)
      (actualNativeColorGramJetBudget432 s p b h z):=by
  let hRF:=(hs.AF z).mul hb
  let hRFsharp:=((hs.AF (star z)).mul hb).adj
  let hRG:=hs.AG z
  let hRGsharp:=(hs.AG (star z)).adj
  let hHc:=ActualNativePathJetBudgetTriple432.one.add (hh.scale (-1))
  exact ((hRF.mul hp).mul hRFsharp).add ((hRG.mul hHc).mul hRGsharp)

def actualNativeColorKTJetBudget432(s p b h zi:ActualNativeJetTriple432)(z:ℂ):ActualNativeJetTriple432:=
  let RFsharp:=(ActualNativeJetTriple432.one.add (s.scale (Complex.exp (star z/2)))).mul b
  let RGsharp:=(s.scale (Complex.exp (star z/2))).add ActualNativeJetTriple432.one
  let Hc:=ActualNativeJetTriple432.one.add (h.scale (-1))
  ((p.mul RFsharp).mul zi).add ((Hc.mul RGsharp).mul zi)

theorem actualNativeColorKTBudget432(S:ActualCountableColorPath F G Read)(P B:ActualCountableColorPath F F Read)(H:ActualCountableColorPath G G Read)(Zinv:ActualCountableColorPath C C Read)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)(bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)(zE:ActualNativeCommonPathJetEnvelope432 Zinv)
    (s p b h zi:ActualNativeJetTriple432)(z:ℂ)
    (hs:ActualNativePathJetBudgetTriple432 S sE s)(hp:ActualNativePathJetBudgetTriple432 P pE p)
    (hb:ActualNativePathJetBudgetTriple432 B bE b)(hh:ActualNativePathJetBudgetTriple432 H hE h)(hz:ActualNativePathJetBudgetTriple432 Zinv zE zi):
    ActualNativePathJetBudgetTriple432 (actualOldNativeColorKT432 S P B H Zinv z) (actualNativeColorKTEnvelope432 S P B H sE pE bE hE Zinv zE z)
      (actualNativeColorKTJetBudget432 s p b h zi z):=by
  let hRFsharp:=((hs.AF (star z)).mul hb).adj
  let hRGsharp:=(hs.AG (star z)).adj
  let hHc:=ActualNativePathJetBudgetTriple432.one.add (hh.scale (-1))
  exact ((hp.mul hRFsharp).mul hz).row ((hHc.mul hRGsharp).mul hz)
#print axioms actualNativeColorGramBudget432
#print axioms actualNativeColorKTBudget432
end
end Step17Source.Occupied.Marked
