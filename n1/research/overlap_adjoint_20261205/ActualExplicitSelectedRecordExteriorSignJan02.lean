import OriginalActualWickRecordCoverage851
import OriginalActualCanonicalOpenWord851

/-! Exact sign ledger of one ORIGINAL recursively generated record.
The physical contractions do not enter the proof. The same finite
rectangular record sign is the signed exterior permutation of its
literal input into surviving opens followed by its ordered pair
endpoints. This is termwise, not inferred from a summed Wick identity. -/
namespace XuGap.ActualWickOrderedRecords851
open XuGap.ActualWickRecordCoverage851 XuGap.ActualCanonicalOpenWord851
open CliffordAlgebra
noncomputable section
variable {S V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Q0" => (0:QuadraticForm ℂ V)

theorem actualOpenProductAppendJan02(u:S→V)(a b:List S):
    openProduct u (a++b)=openProduct u a*openProduct u b:=by
  induction a with
  | nil=>simp [openProduct]
  | cons i a ih=>simp [openProduct,ih,mul_assoc]

/-- The literal two-letter pair has even degree, so it passes
the complete surviving ordered word without any sign. -/
theorem actualPairOpenCommutesJan02(u:S→V)(i j:S)(w:List S):
    openProduct u ([i,j]++w)=openProduct u (w++[i,j]):=by
  induction w with
  | nil=>rfl
  | cons k w ih=>
    simp only [List.cons_append,List.nil_append,openProduct] at ih ⊢
    calc
      _=-(ι Q0 (u i)*(ι Q0 (u k)*(ι Q0 (u j)*openProduct u w))):=by
        rw [←mul_assoc (ι Q0 (u j)),actualExteriorSwap u j k,neg_mul,mul_neg,mul_assoc]
      _=ι Q0 (u k)*(ι Q0 (u i)*(ι Q0 (u j)*openProduct u w)):=by
        rw [←mul_assoc (ι Q0 (u i)),actualExteriorSwap u i k,neg_mul,neg_neg,mul_assoc]
      _= _:=by
        simpa [openProduct] using congrArg (fun z=>ι Q0 (u k)*z) ih

/-- One original first-killer record moves across exactly its
skipped surviving letters. The first-pair case is even. -/
theorem actualFirstContractRecordExteriorSignJan02(u:S→V)(i:S)(w:List S)
    (q:WickRecord S)(hq:q∈firstContractRecords i w):
    openProduct u (i::w)=q.sign • openProduct u (q.opens++pairEndpoints q.pairs):=by
  induction w generalizing q with
  | nil=>simp [firstContractRecords] at hq
  | cons j w ih=>
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨t,ht,rfl⟩
    · simpa [pairEndpoints] using actualPairOpenCommutesJan02 u i j w
    · have hh:=ih t ht
      simp only [List.cons_append,openProduct]
      calc
        _=-(ι Q0 (u j)*(ι Q0 (u i)*openProduct u w)):=by
          rw [←mul_assoc,actualExteriorSwap u i j,neg_mul,mul_assoc]
        _=-(ι Q0 (u j)*(t.sign • openProduct u (t.opens++pairEndpoints t.pairs))):=by
          rw [←hh]
          rfl
        _=_:=by simp [mul_smul_comm,neg_smul]

/-- Every exact original selected record carries its input
exterior shuffle sign. Includes empty records and collisions
(the latter give zero on both sides). -/
theorem actualSelectedRecordExteriorSignJan02(u:S→V)(w:List S)
    (t:WickRecord S)(ht:t∈actualWickRecords w):
    openProduct u w=t.sign • openProduct u (t.opens++pairEndpoints t.pairs):=by
  induction w generalizing t with
  | nil=>
    simp only [actualWickRecords,List.mem_singleton] at ht
    subst t
    simp [openProduct,pairEndpoints]
  | cons i w ih=>
    simp only [actualWickRecords,List.mem_flatMap] at ht
    obtain ⟨r,hr,ht⟩:=ht
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · simp [openProduct,ih r hr,mul_smul_comm]
    · have htail:=ih r hr
      have hcontract:=actualFirstContractRecordExteriorSignJan02 u i r.opens q hq
      rw [openProduct,htail,mul_smul_comm,actualOpenProductAppendJan02,
        ←mul_assoc]
      change r.sign • (openProduct u (i::r.opens)*openProduct u (pairEndpoints r.pairs))=_
      rw [hcontract,smul_mul_assoc,smul_smul,mul_comm r.sign q.sign,
        pairEndpoints_append,←List.append_assoc,actualOpenProductAppendJan02]
end
end XuGap.ActualWickOrderedRecords851
