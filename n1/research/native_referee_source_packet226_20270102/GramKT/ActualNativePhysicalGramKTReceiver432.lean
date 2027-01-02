import ActualNativePhysicalGramKTEvaluated432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "Fine" => ActualOldNativeSpinSite432 n
local notation "Coarse" => ActualOldNativeSpinSite432 m
local notation "Comp" => ActualOldNativeSpinCompression432 n m

theorem actualNativeColorGramEvaluatedBudget432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (sF:ActualNativePathField432 S X)(pF:ActualNativePathField432 P X)(bF:ActualNativePathField432 B X)(hF:ActualNativePathField432 H X)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)(bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)
    (s:Set X)(ho:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)(x:X)(hx:x∈s)
    (hs:ActualNativeCommonFieldJetBound432 S sF sE s)(hp:ActualNativeCommonFieldJetBound432 P pF pE s)
    (hb:ActualNativeCommonFieldJetBound432 B bF bE s)(hh:ActualNativeCommonFieldJetBound432 H hF hE s)
    (ws:ActualNativeWeightOne432 S)(wp:ActualNativeWeightOne432 P)(wb:ActualNativeWeightOne432 B)(wh:ActualNativeWeightOne432 H)
    (st pt bt ht:ActualNativeJetTriple432)(z:ℂ)(fs:st.Finite)(fp:pt.Finite)(fb:bt.Finite)(fh:ht.Finite)
    (bs:ActualNativePathJetBudgetTriple432 S sE st)(bp:ActualNativePathJetBudgetTriple432 P pE pt)
    (bb:ActualNativePathJetBudgetTriple432 B bE bt)(bh:ActualNativePathJetBudgetTriple432 H hE ht):
    ActualNativeEvaluatedJetBudget432 (fun i j y=>(actualOldNativeColorGram432
      (actualNativePathFieldAt432 S sF y) (actualNativePathFieldAt432 P pF y)
      (actualNativePathFieldAt432 B bF y) (actualNativePathFieldAt432 H hF y) z).signed i j) x
      (actualNativeColorGramJetBudget432 st pt bt ht z):=by
  have a:=actualNativePathJetTripleEvaluated432 (actualOldNativeColorGram432 S P B H z)
    (actualNativeColorGramField432 S P B H sF pF bF hF z)
    (actualNativeColorGramEnvelope432 S P B H sE pE bE hE z) s ho hc x0 hx0
    (actualNativeColorGramFieldBound432 S P B H sF pF bF hF sE pE bE hE z s hs hp hb hh)
    (actualNativeColorGramWeight432 S P B H z ws wp wb wh) _
    (actualNativeColorGramJetFinite432 st pt bt ht z fs fp fb fh)
    (actualNativeColorGramBudget432 S P B H sE pE bE hE st pt bt ht z bs bp bb bh) x hx
  simpa only [actualNativeColorGramFieldAt432] using a

theorem actualNativeColorKTEvaluatedBudget432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (Z:ActualCountableColorPath Comp Comp Read)
    (sF:ActualNativePathField432 S X)(pF:ActualNativePathField432 P X)(bF:ActualNativePathField432 B X)(hF:ActualNativePathField432 H X)(zF:ActualNativePathField432 Z X)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)(bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)(zE:ActualNativeCommonPathJetEnvelope432 Z)
    (s:Set X)(ho:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)(x:X)(hx:x∈s)
    (hs:ActualNativeCommonFieldJetBound432 S sF sE s)(hp:ActualNativeCommonFieldJetBound432 P pF pE s)
    (hb:ActualNativeCommonFieldJetBound432 B bF bE s)(hh:ActualNativeCommonFieldJetBound432 H hF hE s)(hz:ActualNativeCommonFieldJetBound432 Z zF zE s)
    (ws:ActualNativeWeightOne432 S)(wp:ActualNativeWeightOne432 P)(wb:ActualNativeWeightOne432 B)(wh:ActualNativeWeightOne432 H)(wz:ActualNativeWeightOne432 Z)
    (st pt bt ht zt:ActualNativeJetTriple432)(z:ℂ)(fs:st.Finite)(fp:pt.Finite)(fb:bt.Finite)(fh:ht.Finite)(fz:zt.Finite)
    (bs:ActualNativePathJetBudgetTriple432 S sE st)(bp:ActualNativePathJetBudgetTriple432 P pE pt)
    (bb:ActualNativePathJetBudgetTriple432 B bE bt)(bh:ActualNativePathJetBudgetTriple432 H hE ht)(bz:ActualNativePathJetBudgetTriple432 Z zE zt):
    ActualNativeEvaluatedJetBudget432 (fun i j y=>(actualOldNativeColorKT432
      (actualNativePathFieldAt432 S sF y) (actualNativePathFieldAt432 P pF y)
      (actualNativePathFieldAt432 B bF y) (actualNativePathFieldAt432 H hF y) (actualNativePathFieldAt432 Z zF y) z).signed i j) x
      (actualNativeColorKTJetBudget432 st pt bt ht zt z):=by
  have a:=actualNativePathJetTripleEvaluated432 (actualOldNativeColorKT432 S P B H Z z)
    (actualNativeColorKTField432 S P B H sF pF bF hF Z zF z)
    (actualNativeColorKTEnvelope432 S P B H sE pE bE hE Z zE z) s ho hc x0 hx0
    (actualNativeColorKTFieldBound432 S P B H sF pF bF hF sE pE bE hE Z zF zE z s hs hp hb hh hz)
    (actualNativeColorKTWeight432 S P B H Z z ws wp wb wh wz) _
    (actualNativeColorKTJetFinite432 st pt bt ht zt z fs fp fb fh fz)
    (actualNativeColorKTBudget432 S P B H Z sE pE bE hE zE st pt bt ht zt z bs bp bb bh bz) x hx
  simpa only [actualNativeColorKTFieldAt432] using a
#print axioms actualNativeColorGramEvaluatedBudget432
#print axioms actualNativeColorKTEvaluatedBudget432
end
end Step17Source.Occupied.Marked
