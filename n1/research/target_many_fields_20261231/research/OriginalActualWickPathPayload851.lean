import OriginalActualWickRecordCoverage851
import OriginalActualCanonicalOpenWord851
import OriginalActualWholeMatchingAggregate851Port
import Mathlib.Tactic

/-! Actual original fixed target exterior coefficient of one literal
valid path-resolved matching. Unit sign is not independently assumed:
it is the actual ordered Wick record sign times the exact canonical
open-word sort/collision sign. For each literal path occurrence its
complex coefficient is retained separately; absolute products only
after the complete signed coefficient has been defined. -/
namespace XuGap.ActualWickPathPayload851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualCanonicalOpenWord851
open XuGap.MagneticGrid
open scoped BigOperators
noncomputable section
variable {S Out K:Type}[Fintype S][DecidableEq S][LinearOrder Out][LT K]

def actualOutputRecordSign (t:WickRecord S)(openWord target:List Out):ℂ:=
  match actualCanonicalOpen openWord with
  | none=>0
  | some (a,w)=>if w=target then t.sign*a else 0

omit [Fintype S] [DecidableEq S] in
theorem actualOutputRecordSignBound (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w)
    (openWord target:List Out):
    ‖actualOutputRecordSign t openWord target‖≤1:=by
  classical
  unfold actualOutputRecordSign
  cases hh:actualCanonicalOpen openWord with
  | none=>simp
  | some q=>
    rcases q with ⟨a,v⟩
    by_cases he:v=target
    · change ‖if v=target then t.sign*a else 0‖≤1
      rw [if_pos he,norm_mul,actualWickSign w t ht,(actualCanonicalOpenData openWord a v hh).1]
      norm_num
    · simp [he]

variable {T:S→Type*}[∀ s,Fintype (T s)]

def actualSignedPathPiece (key:S↪K)(dec:∀ s,T s→ActualChoice851 K)
    (coeff:∀ s,T s→ℂ)(word:List S)
    (record:(∀ s,T s)→Option {t:WickRecord S//t∈actualWickRecords word})
    (openWord:(∀ s,T s)→List Out)(target:List Out)(d:∀ s,T s):ℂ:=by
  classical
  exact if actualJoinedDecorationValid432 key (fun s=>actualChoiceDecoration851 (dec s (d s))) then
    match record d with
    | none=>0
    | some t=>actualOutputRecordSign t.val (openWord d) target*(∏ s,coeff s (d s))
    else 0

omit [DecidableEq S] [(s : S) → Fintype (T s)] in
theorem actualSignedPathPieceTerm (key:S↪K)(dec:∀ s,T s→ActualChoice851 K)
    (coeff:∀ s,T s→ℂ)(word:List S)
    (record:(∀ s,T s)→Option {t:WickRecord S//t∈actualWickRecords word})
    (openWord:(∀ s,T s)→List Out)(target:List Out)(d:∀ s,T s):
    ‖actualSignedPathPiece key dec coeff word record openWord target d‖≤
      actualValidPathBareWeight851 key dec (fun s t=>‖coeff s t‖) d:=by
  classical
  unfold actualSignedPathPiece actualValidPathBareWeight851
  by_cases hv:actualJoinedDecorationValid432 key (fun s=>actualChoiceDecoration851 (dec s (d s)))
  · rw [if_pos hv,if_pos hv]
    cases hr:record d with
    | none=>simpa using Finset.prod_nonneg (fun s _=>norm_nonneg (coeff s (d s)))
    | some t=>
      rw [norm_mul, norm_prod]
      exact (mul_le_mul_of_nonneg_right (actualOutputRecordSignBound word t.val t.property (openWord d) target)
        (Finset.prod_nonneg (fun s _=>norm_nonneg (coeff s (d s))))).trans_eq (one_mul _)
  · simp [hv]

theorem actualSignedPathCompleteBound (key:S↪K)(dec:∀ s,T s→ActualChoice851 K)
    (coeff:∀ s,T s→ℂ)(word:List S)
    (record:(∀ s,T s)→Option {t:WickRecord S//t∈actualWickRecords word})
    (openWord:(∀ s,T s)→List Out)(target:List Out)(u r:ℝ)(hu:0<u)
    (hrow:∀ s,∑ t,‖coeff s t‖*actualPathAux851 u (dec s t)≤r):
    ‖∑ d:∀ s,T s,actualSignedPathPiece key dec coeff word record openWord target d‖≤r^(Fintype.card S):=
  actualFullPathSignedPayloadBound851 key dec (fun s t=>‖coeff s t‖) u r hu
    (fun _ _=>norm_nonneg _) hrow _ (actualSignedPathPieceTerm key dec coeff word record openWord target)

end
end XuGap.ActualWickPathPayload851
#print axioms XuGap.ActualWickPathPayload851.actualOutputRecordSignBound
#print axioms XuGap.ActualWickPathPayload851.actualSignedPathPieceTerm
#print axioms XuGap.ActualWickPathPayload851.actualSignedPathCompleteBound
