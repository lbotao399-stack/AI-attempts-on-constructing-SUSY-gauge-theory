import ActualNativePhysicalGramKTBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I J K Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

def ActualNativeWeightOne432(A:ActualCountableColorPath I J Read):Prop:=∀i j p,1≤A.weight i j p
namespace ActualNativeWeightOne432
theorem one [DecidableEq I]:ActualNativeWeightOne432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read):=by intro i j p;exact le_rfl
theorem mul {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (ha:ActualNativeWeightOne432 A)(hb:ActualNativeWeightOne432 B):ActualNativeWeightOne432 (A.mul B):=by
  intro i k p; exact one_le_mul_of_one_le_of_one_le (ha i p.1 p.2.1) (hb p.1 k p.2.2)
theorem adj {A:ActualCountableColorPath I J Read}(ha:ActualNativeWeightOne432 A):ActualNativeWeightOne432 A.adj:=by intro i j p;exact ha j i p
theorem add {A B:ActualCountableColorPath I J Read}(ha:ActualNativeWeightOne432 A)(hb:ActualNativeWeightOne432 B):ActualNativeWeightOne432 (A.add B):=by
  intro i j p; cases p with | inl p=>exact ha i j p | inr p=>exact hb i j p
theorem scale {A:ActualCountableColorPath I J Read}(ha:ActualNativeWeightOne432 A)(z:ℂ):ActualNativeWeightOne432 (A.scale z):=ha
theorem row {A:ActualCountableColorPath I K Read}{B:ActualCountableColorPath J K Read}(ha:ActualNativeWeightOne432 A)(hb:ActualNativeWeightOne432 B):ActualNativeWeightOne432 (A.row B):=by
  intro i k p; cases i with | inl i=>exact ha i k p | inr i=>exact hb i k p
end ActualNativeWeightOne432

def ActualNativeEvaluatedJetBudget432(f:(I×Fin 3)→(J×Fin 3)→X→ℂ)(x:X)(b:ActualNativeJetTriple432):Prop:=
    (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤b.1) ∧
    (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤b.1) ∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤b.2.1) ∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤b.2.1) ∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*b.2.2) ∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*b.2.2)

theorem actualNativePathJetTripleEvaluated432(A:ActualCountableColorPath I J Read)(F:ActualNativePathField432 A X)
    (E:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)
    (hF:ActualNativeCommonFieldJetBound432 A F E s)(hW:ActualNativeWeightOne432 A)(b:ActualNativeJetTriple432)
    (hb:b.Finite)(hB:ActualNativePathJetBudgetTriple432 A E b)(x:X)(hx:x∈s):
    ActualNativeEvaluatedJetBudget432 (fun i j y=>(actualNativePathFieldAt432 A F y).signed i j) x b:=by
  exact actualNativeCommonPathEvaluatedDerivativeBudget432 A F E s hs hc x0 hx0 hF hW b.1 b.2.1 b.2.2
    hb.1 hb.2.1 hb.2.2 hB.value hB.first hB.second x hx

variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Fine" => ActualOldNativeSpinSite432 n
local notation "Coarse" => ActualOldNativeSpinSite432 m
local notation "Comp" => ActualOldNativeSpinCompression432 n m

theorem actualNativeColorGramWeight432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)(z:ℂ)
    (hs:ActualNativeWeightOne432 S)(hp:ActualNativeWeightOne432 P)(hb:ActualNativeWeightOne432 B)(hh:ActualNativeWeightOne432 H):
    ActualNativeWeightOne432 (actualOldNativeColorGram432 S P B H z):=by
  let hRF:=(show ActualNativeWeightOne432 (actualOldNativeColorAF432 S z) from actualNativeAFWeight432 S z hs).mul hb
  let hRFs:=((show ActualNativeWeightOne432 (actualOldNativeColorAF432 S (star z)) from actualNativeAFWeight432 S (star z) hs).mul hb).adj
  let hRG:ActualNativeWeightOne432 (actualOldNativeColorAG432 S z):=actualNativeAGWeight432 S z hs
  let hRGs:=(show ActualNativeWeightOne432 (actualOldNativeColorAG432 S (star z)) from actualNativeAGWeight432 S (star z) hs).adj
  let hHc:=(ActualNativeWeightOne432.one (I:=Coarse) (Read:=Read)).add (hh.scale (-1))
  exact ((hRF.mul hp).mul hRFs).add ((hRG.mul hHc).mul hRGs)

theorem actualNativeColorKTWeight432(S:ActualCountableColorPath Fine Coarse Read)
    (P B:ActualCountableColorPath Fine Fine Read)(H:ActualCountableColorPath Coarse Coarse Read)
    (Z:ActualCountableColorPath Comp Comp Read)(z:ℂ)
    (hs:ActualNativeWeightOne432 S)(hp:ActualNativeWeightOne432 P)(hb:ActualNativeWeightOne432 B)
    (hh:ActualNativeWeightOne432 H)(hz:ActualNativeWeightOne432 Z):
    ActualNativeWeightOne432 (actualOldNativeColorKT432 S P B H Z z):=by
  let hRFs:=((show ActualNativeWeightOne432 (actualOldNativeColorAF432 S (star z)) from actualNativeAFWeight432 S (star z) hs).mul hb).adj
  let hRGs:=(show ActualNativeWeightOne432 (actualOldNativeColorAG432 S (star z)) from actualNativeAGWeight432 S (star z) hs).adj
  let hHc:=(ActualNativeWeightOne432.one (I:=Coarse) (Read:=Read)).add (hh.scale (-1))
  exact ((hp.mul hRFs).mul hz).row ((hHc.mul hRGs).mul hz)

theorem actualNativeColorGramJetFinite432(s p b h:ActualNativeJetTriple432)(z:ℂ)
    (hs:s.Finite)(hp:p.Finite)(hb:b.Finite)(hh:h.Finite):(actualNativeColorGramJetBudget432 s p b h z).Finite:=by
  unfold actualNativeColorGramJetBudget432
  dsimp only
  apply ActualNativeJetTriple432.finite_add
  · exact ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul
      (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_scale hs _)) hb) hp)
      (ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_scale hs _)) hb)
  · exact ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul
      (ActualNativeJetTriple432.finite_add (ActualNativeJetTriple432.finite_scale hs _) ActualNativeJetTriple432.finite_one)
      (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_scale hh _)))
      (ActualNativeJetTriple432.finite_add (ActualNativeJetTriple432.finite_scale hs _) ActualNativeJetTriple432.finite_one)

theorem actualNativeColorKTJetFinite432(s p b h zi:ActualNativeJetTriple432)(z:ℂ)
    (hs:s.Finite)(hp:p.Finite)(hb:b.Finite)(hh:h.Finite)(hz:zi.Finite):(actualNativeColorKTJetBudget432 s p b h zi z).Finite:=by
  unfold actualNativeColorKTJetBudget432
  dsimp only
  apply ActualNativeJetTriple432.finite_add
  · exact ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul hp
      (ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_scale hs _)) hb)) hz
  · exact ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul
      (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_scale hh _))
      (ActualNativeJetTriple432.finite_add (ActualNativeJetTriple432.finite_scale hs _) ActualNativeJetTriple432.finite_one)) hz

#print axioms actualNativePathJetTripleEvaluated432
#print axioms actualNativeColorGramWeight432
#print axioms actualNativeColorKTWeight432
#print axioms actualNativeColorGramJetFinite432
#print axioms actualNativeColorKTJetFinite432
end
end Step17Source.Occupied.Marked
