import ActualNativePhysicalAFAGBudget432
import ActualNativeCommonPathEvaluatedDerivativeBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]{Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m
local notation "C" => ActualOldNativeSpinCompression432 n m

theorem actualNativeAFFieldSignedAt432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(z:ℂ)(x:X)(i:C×Fin 3)(j:F×Fin 3):
    (∑'p:(actualOldNativeColorAF432 S z).Path i.1 j.1,actualNativeAFField432 S f z i.1 j.1 p x i.2 j.2)=
      (actualOldNativeColorAF432 (actualNativePathFieldAt432 S f x) z).signed i j:=by
  rcases i with ⟨i,c⟩
  cases i <;> rfl

theorem actualNativeAGFieldSignedAt432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(z:ℂ)(x:X)(i:C×Fin 3)(j:G×Fin 3):
    (∑'p:(actualOldNativeColorAG432 S z).Path i.1 j.1,actualNativeAGField432 S f z i.1 j.1 p x i.2 j.2)=
      (actualOldNativeColorAG432 (actualNativePathFieldAt432 S f x) z).signed i j:=by
  rcases i with ⟨i,c⟩
  cases i <;> rfl

theorem actualNativeAFWeight432(S:ActualCountableColorPath F G Read)(z:ℂ)(hW:∀i j p,1≤S.weight i j p):
    ∀i j p,1≤(actualOldNativeColorAF432 S z).weight i j p:=by
  intro i j p
  cases i with
  | inl i=>exact le_rfl
  | inr i=>exact hW j i.val p

theorem actualNativeAGWeight432(S:ActualCountableColorPath F G Read)(z:ℂ)(hW:∀i j p,1≤S.weight i j p):
    ∀i j p,1≤(actualOldNativeColorAG432 S z).weight i j p:=by
  intro i j p
  cases i with
  | inl i=>exact hW i.val j p
  | inr i=>exact le_rfl

theorem actualNativeAFEvaluatedBudget432(S:ActualCountableColorPath F G Read)(g:ActualNativePathField432 S X)(P:ActualNativeCommonPathJetEnvelope432 S)(z:ℂ)
    (s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)(x:X)(hx:x∈s)
    (hF:ActualNativeCommonFieldJetBound432 S g P s)(hW:∀i j p,1≤S.weight i j p)
    (b0 b1 b2:ℝ≥0∞)(hb0:b0≠⊤)(hb1:b1≠⊤)(hb2:b2≠⊤)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e0) b0)
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e1) b1)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e2) b2):
    let t:=ENNReal.ofReal ‖Complex.exp (z/2)‖
    let f:=fun (i:C×Fin 3)(j:F×Fin 3)(y:X)=>(actualOldNativeColorAF432 (actualNativePathFieldAt432 S g y) z).signed i j
    (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤1+t*b0)∧
    (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤1+t*b0)∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤0+t*b1)∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤0+t*b1)∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*(0+t*b2))∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*(0+t*b2)):=by
  let A:=actualOldNativeColorAF432 S z
  let E:=actualNativeAFEnvelope432 S P z
  let Ff:=actualNativeAFField432 S g z
  let t:=ENNReal.ofReal ‖Complex.exp (z/2)‖
  let B0:=1+t*b0
  let B1:=0+t*b1
  let B2:=0+t*b2
  have hf0:B0≠⊤:=by dsimp [B0,t];finiteness
  have hf1:B1≠⊤:=by dsimp [B1,t];finiteness
  have hf2:B2≠⊤:=by dsimp [B2,t];finiteness
  have hP:=actualNativeAFEnvelopeBudget432 S P z b0 b1 b2 h0 h1 h2
  have hd:=actualNativeCommonPathEvaluatedDerivativeBudget432 A Ff E s hs hc x0 hx0
    (actualNativeAFFieldBound432 S g P s z hF) (actualNativeAFWeight432 S z hW)
    B0 B1 B2 hf0 hf1 hf2 hP.1 hP.2.1 hP.2.2 x hx
  have heq:(fun (i:C×Fin 3)(j:F×Fin 3)(y:X)=>∑'p:A.Path i.1 j.1,Ff i.1 j.1 p y i.2 j.2)=
    (fun i j y=>(actualOldNativeColorAF432 (actualNativePathFieldAt432 S g y) z).signed i j):=by
    funext i j y; exact actualNativeAFFieldSignedAt432 S g z y i j
  exact heq ▸ hd
#print axioms actualNativeAFEvaluatedBudget432

theorem actualNativeAGEvaluatedBudget432(S:ActualCountableColorPath F G Read)(g:ActualNativePathField432 S X)(P:ActualNativeCommonPathJetEnvelope432 S)(z:ℂ)
    (s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)(x:X)(hx:x∈s)
    (hF:ActualNativeCommonFieldJetBound432 S g P s)(hW:∀i j p,1≤S.weight i j p)
    (b0 b1 b2:ℝ≥0∞)(hb0:b0≠⊤)(hb1:b1≠⊤)(hb2:b2≠⊤)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e0) b0)
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e1) b1)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e2) b2):
    let t:=ENNReal.ofReal ‖Complex.exp (z/2)‖
    let f:=fun (i:C×Fin 3)(j:G×Fin 3)(y:X)=>(actualOldNativeColorAG432 (actualNativePathFieldAt432 S g y) z).signed i j
    (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤t*b0+1)∧
    (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤t*b0+1)∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤t*b1+0)∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤t*b1+0)∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*(t*b2+0))∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*(t*b2+0)):=by
  let A:=actualOldNativeColorAG432 S z
  let E:=actualNativeAGEnvelope432 S P z
  let Ff:=actualNativeAGField432 S g z
  let t:=ENNReal.ofReal ‖Complex.exp (z/2)‖
  let B0:=t*b0+1
  let B1:=t*b1+0
  let B2:=t*b2+0
  have hf0:B0≠⊤:=by dsimp [B0,t];finiteness
  have hf1:B1≠⊤:=by dsimp [B1,t];finiteness
  have hf2:B2≠⊤:=by dsimp [B2,t];finiteness
  have hP:=actualNativeAGEnvelopeBudget432 S P z b0 b1 b2 h0 h1 h2
  have hd:=actualNativeCommonPathEvaluatedDerivativeBudget432 A Ff E s hs hc x0 hx0
    (actualNativeAGFieldBound432 S g P s z hF) (actualNativeAGWeight432 S z hW)
    B0 B1 B2 hf0 hf1 hf2 hP.1 hP.2.1 hP.2.2 x hx
  have heq:(fun (i:C×Fin 3)(j:G×Fin 3)(y:X)=>∑'p:A.Path i.1 j.1,Ff i.1 j.1 p y i.2 j.2)=
    (fun i j y=>(actualOldNativeColorAG432 (actualNativePathFieldAt432 S g y) z).signed i j):=by
    funext i j y; exact actualNativeAGFieldSignedAt432 S g z y i j
  exact heq ▸ hd
#print axioms actualNativeAGEvaluatedBudget432

end
end Step17Source.Occupied.Marked
