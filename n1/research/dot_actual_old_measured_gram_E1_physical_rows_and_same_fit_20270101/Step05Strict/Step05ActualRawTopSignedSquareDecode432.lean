import Step05ActualRawTopAxialSwapFactors432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948

variable {n:ℕ}[NeZero n]

def rawTopSignedAxis432:Step→Fin 4
  | .inl i=>i
  | .inr i=>i

def rawTopSignedPositive432:Step→Bool
  | .inl _=>true
  | .inr _=>false

/-- Path from the current square corner to its true positive
lower corner. For double-negative use reversed j then i. -/
def rawTopSignedSquareRebase432(s t:Step):List Step:=
  (if rawTopSignedPositive432 s then [] else [s])++
    (if rawTopSignedPositive432 t then [] else [t])

def rawTopPositiveSquareGroup432(U:Config n)(x:Site n)(j i:Fin 4):SU2:=
  U (x,j)*U (advance x j,i)*(U (advance x i,j))⁻¹*(U (x,i))⁻¹

def rawTopSquareDecodeGroup432(U:Config n)(x:Site n)(f:RawTopAxialSwapFactor432):SU2:=
  let pre:=f.pre++rawTopSignedSquareRebase432 f.s f.t
  let u:=signedTransport U x pre
  let y:=endSigned x pre
  let z:=rawTopPositiveSquareGroup432 U y (rawTopSignedAxis432 f.s) (rawTopSignedAxis432 f.t)
  u*(if rawTopSignedPositive432 f.s=rawTopSignedPositive432 f.t then z else z⁻¹)*u⁻¹

theorem rawTopSignedSquareDecodeExact432(U:Config n)(x:Site n)(f:RawTopAxialSwapFactor432):
    rawTopAxialSwapGroup432 U x f=rawTopSquareDecodeGroup432 U x f:=by
  rcases f with ⟨p,s,t⟩
  rcases s with j|j <;> rcases t with i|i
  all_goals
    simp only [rawTopAxialSwapGroup432,rawTopSquareDecodeGroup432,
      rawTopSignedSquareRebase432,rawTopSignedPositive432,rawTopSignedAxis432,
      Bool.true_eq_false,Bool.false_eq_true,if_true,if_false,List.nil_append,List.append_nil,
      List.cons_append,signedTransport_append, endSigned_append,endSigned, signedTransport,stepEnd,stepUnit,
      rawTopPositiveSquareGroup432,advance_retreat,retreat_advance,advance_retreat_comm,
      retreat_comm,mul_one]
  all_goals group

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopSignedSquareDecodeExact432
