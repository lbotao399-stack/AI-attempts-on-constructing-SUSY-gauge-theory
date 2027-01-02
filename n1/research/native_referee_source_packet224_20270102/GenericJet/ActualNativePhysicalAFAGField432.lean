import ActualNativeCommonFieldRestrictedRow432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {I Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

def actualNativeIdentityPathField432[DecidableEq I]:ActualNativePathField432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) X:=
  fun i j _ _=>if i=j then 1 else 0

theorem actualNativeIdentityPathFieldBound432[DecidableEq I](s:Set X):
    ActualNativeCommonFieldJetBound432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read)
      actualNativeIdentityPathField432 actualNativePathOneEnvelope432 s:=by
  constructor
  · intro i j p c d; exact contDiff_const
  · intro i j p c d x hx
    by_cases hij:i=j <;> by_cases hcd:c=d <;> simp [actualNativeIdentityPathField432,actualNativePathOneEnvelope432,Matrix.one_apply,hij,hcd]
  · intro i j p c d x hx u hu
    simp [actualNativeIdentityPathField432,actualNativePathOneEnvelope432]
  · intro i j p c d x hx u hu
    simp [actualNativeIdentityPathField432,actualNativePathOneEnvelope432,iteratedDeriv_succ,iteratedDeriv_one]

theorem actualNativeIdentityPathFieldAt432[DecidableEq I](x:X):
    actualNativePathFieldAt432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) actualNativeIdentityPathField432 x=ActualCountableColorPath.one:=rfl

theorem actualNativeIdentityPathEnvelopeBudget432[DecidableEq I]:
    let A:ActualCountableColorPath I I Read:=ActualCountableColorPath.one
    let P:ActualNativeCommonPathJetEnvelope432 A:=actualNativePathOneEnvelope432
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) 1 ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) 0 ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) 0:=by
  constructor
  · rw [actualNativePathOneEnvelopeValueBank432]
    exact ⟨fun i=>le_of_eq (actualOldNativeColorPathOneRowPrice432 i),fun j=>le_of_eq (actualOldNativeColorPathOneColPrice432 j)⟩
  · exact ⟨actualNativePathZeroEnvelopeBudget432 _,actualNativePathZeroEnvelopeBudget432 _⟩

variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m
local notation "C" => ActualOldNativeSpinCompression432 n m

def actualNativeFinePlusEmb432:ActualOldNativeSpinFinePlus432 n↪F:=⟨Subtype.val,Subtype.val_injective⟩
def actualNativeCoarseMinusEmb432:ActualOldNativeSpinCoarseMinus432 m↪G:=⟨Subtype.val,Subtype.val_injective⟩

/-- Literal actual AF and AG fields use the original dependent paths
rather than identifying two record implementations by definitional equality. -/
def actualNativeAFField432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(z:ℂ):
    ActualNativePathField432 (actualOldNativeColorAF432 S z) X:=
  fun i j=>match i with
    | .inl p=>fun _ _=>if p.val=j then 1 else 0
    | .inr q=>fun path x=>Complex.exp (z/2) • (f j q.val path x)ᴴ

def actualNativeAGField432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(z:ℂ):
    ActualNativePathField432 (actualOldNativeColorAG432 S z) X:=
  fun i j=>match i with
    | .inl p=>fun path x=>Complex.exp (z/2) • f p.val j path x
    | .inr q=>fun _ _=>if q.val=j then 1 else 0

def actualNativeAFEnvelope432(S:ActualCountableColorPath F G Read)(P:ActualNativeCommonPathJetEnvelope432 S)(z:ℂ):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeColorAF432 S z) where
  e0 i j:=match i with
    | .inl p=>fun _ c d=>if p.val=j ∧ c=d then 1 else 0
    | .inr q=>fun path c d=>‖Complex.exp (z/2)‖*P.e0 j q.val path d c
  e1 i j:=match i with
    | .inl _=>fun _ _ _=>0
    | .inr q=>fun path c d=>‖Complex.exp (z/2)‖*P.e1 j q.val path d c
  e2 i j:=match i with
    | .inl _=>fun _ _ _=>0
    | .inr q=>fun path c d=>‖Complex.exp (z/2)‖*P.e2 j q.val path d c
  pos0 i j p c d:=by cases i with
    | inl i=>change 0≤(if i.val=j ∧ c=d then (1:ℝ) else 0); split <;> norm_num
    | inr i=>exact mul_nonneg (norm_nonneg _) (P.pos0 j i.val p d c)
  pos1 i j p c d:=by cases i with
    | inl i=>exact le_rfl
    | inr i=>exact mul_nonneg (norm_nonneg _) (P.pos1 j i.val p d c)
  pos2 i j p c d:=by cases i with
    | inl i=>exact le_rfl
    | inr i=>exact mul_nonneg (norm_nonneg _) (P.pos2 j i.val p d c)

def actualNativeAGEnvelope432(S:ActualCountableColorPath F G Read)(P:ActualNativeCommonPathJetEnvelope432 S)(z:ℂ):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeColorAG432 S z) where
  e0 i j:=match i with
    | .inl p=>fun path c d=>‖Complex.exp (z/2)‖*P.e0 p.val j path c d
    | .inr q=>fun _ c d=>if q.val=j ∧ c=d then 1 else 0
  e1 i j:=match i with
    | .inl p=>fun path c d=>‖Complex.exp (z/2)‖*P.e1 p.val j path c d
    | .inr _=>fun _ _ _=>0
  e2 i j:=match i with
    | .inl p=>fun path c d=>‖Complex.exp (z/2)‖*P.e2 p.val j path c d
    | .inr _=>fun _ _ _=>0
  pos0 i j p c d:=by cases i with
    | inl i=>exact mul_nonneg (norm_nonneg _) (P.pos0 i.val j p c d)
    | inr i=>change 0≤(if i.val=j ∧ c=d then (1:ℝ) else 0); split <;> norm_num
  pos1 i j p c d:=by cases i with
    | inl i=>exact mul_nonneg (norm_nonneg _) (P.pos1 i.val j p c d)
    | inr i=>exact le_rfl
  pos2 i j p c d:=by cases i with
    | inl i=>exact mul_nonneg (norm_nonneg _) (P.pos2 i.val j p c d)
    | inr i=>exact le_rfl

theorem actualNativeAFFieldBound432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(P:ActualNativeCommonPathJetEnvelope432 S)(s:Set X)(z:ℂ)
    (hf:ActualNativeCommonFieldJetBound432 S f P s):
    ActualNativeCommonFieldJetBound432 (actualOldNativeColorAF432 S z) (actualNativeAFField432 S f z) (actualNativeAFEnvelope432 S P z) s:=by
  let hI:ActualNativeCommonFieldJetBound432 (ActualCountableColorPath.one:ActualCountableColorPath F F Read) actualNativeIdentityPathField432 actualNativePathOneEnvelope432 s:=actualNativeIdentityPathFieldBound432 s
  let hS:=hf.adj.scale (Complex.exp (z/2))
  constructor
  · intro i; cases i with | inl p=>exact hI.smooth p.val | inr q=>exact hS.smooth q.val
  · intro i; cases i with | inl p=>exact hI.value p.val | inr q=>exact hS.value q.val
  · intro i; cases i with | inl p=>exact hI.first p.val | inr q=>exact hS.first q.val
  · intro i; cases i with | inl p=>exact hI.second p.val | inr q=>exact hS.second q.val

theorem actualNativeAGFieldBound432(S:ActualCountableColorPath F G Read)(f:ActualNativePathField432 S X)(P:ActualNativeCommonPathJetEnvelope432 S)(s:Set X)(z:ℂ)
    (hf:ActualNativeCommonFieldJetBound432 S f P s):
    ActualNativeCommonFieldJetBound432 (actualOldNativeColorAG432 S z) (actualNativeAGField432 S f z) (actualNativeAGEnvelope432 S P z) s:=by
  let hI:ActualNativeCommonFieldJetBound432 (ActualCountableColorPath.one:ActualCountableColorPath G G Read) actualNativeIdentityPathField432 actualNativePathOneEnvelope432 s:=actualNativeIdentityPathFieldBound432 s
  let hS:=hf.scale (Complex.exp (z/2))
  constructor
  · intro i; cases i with | inl p=>exact hS.smooth p.val | inr q=>exact hI.smooth q.val
  · intro i; cases i with | inl p=>exact hS.value p.val | inr q=>exact hI.value q.val
  · intro i; cases i with | inl p=>exact hS.first p.val | inr q=>exact hI.first q.val
  · intro i; cases i with | inl p=>exact hS.second p.val | inr q=>exact hI.second q.val
#print axioms actualNativeAFFieldBound432
#print axioms actualNativeAGFieldBound432
end
end Step17Source.Occupied.Marked
