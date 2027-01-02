import ActualExplicitSelectedRecordExteriorSignJan02
import OriginalActualExteriorCoefficientRead851

/-! Exact selected record sign under actual component
restriction. Formal positions remain distinct even if the
physical output targets later collide. Only literal selected
records occur, with the original record recursion signs.
Source candidate pending original larger native coimport. -/
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
open XuGap.ActualWickRecordCoverage851 XuGap.ActualCanonicalOpenWord851
open XuGap.ActualExteriorCoefficientRead851
open CliffordAlgebra
variable {S:Type*}[LinearOrder S][Fintype S]
local notation "word" => openProduct (signedBasis S)
local notation "coef" => actualOutputCoefficient (O:=S)
local notation "Ext" => ExteriorAlgebra ℂ (S→₀ℂ)

/-- Original literal insertion cannot reject a new distinct
formal position. This is exactly the original insertOpen
recursion, not an inferred exterior nonzero assertion. -/
theorem actualSelectedInsertDistinctJan02(i:S)(w:List S)(h:i∉w):
    insertOpen i w≠none:=by
  induction w with
  | nil=>simp [insertOpen]
  | cons j w ih=>
    have hij:i≠j:=fun he=>h (by simp [he])
    have hw:i∉w:=fun hi=>h (by simp [hi])
    simp only [insertOpen,if_neg hij]
    split
    · simp
    · have hn:=ih hw
      cases h0:insertOpen i w <;> simp_all

theorem actualSelectedCanonicalDistinctJan02(w:List S)(hw:w.Nodup):
    actualCanonicalOpen w≠none:=by
  induction w with
  | nil=>simp [actualCanonicalOpen]
  | cons i w ih=>
    have hi:i∉w:=(List.nodup_cons.mp hw).1
    have ht:w.Nodup:=(List.nodup_cons.mp hw).2
    have hn:=ih ht
    cases h0:actualCanonicalOpen w with
    | none=>exact False.elim (hn h0)
    | some q=>
      have hp:¬i∈q.2:=fun hm=>hi ((actualCanonicalOpenData w q.1 q.2 h0).2.1.mem_iff.mp hm)
      have h1:=actualSelectedInsertDistinctJan02 i q.2 hp
      cases hh:insertOpen i q.2 <;> simp_all [actualCanonicalOpen]

/-- The canonical basis coefficient of a literal distinct
input word is nonzero, even when physical targets collide. -/
theorem actualSelectedDistinctWordCoeffNonzeroJan02(w:List S)(hw:w.Nodup):
    coef w.toFinset (word w)≠0:=by
  classical
  cases he:actualCanonicalOpen w with
  | none=>exact False.elim (actualSelectedCanonicalDistinctJan02 w hw he)
  | some p=>
    rcases p with ⟨q,l⟩
    rw [actualCanonicalCoefficient,he]
    have hd:=actualCanonicalOpenData w q l he
    rw [hd.2.1.toFinset_eq,if_pos rfl]
    exact fun h=>by simpa [h] using hd.1

/-- Product of selected literal records on distinct component
input lists. The sign of each record occurs precisely once. -/
theorem actualSelectedRecordListFactorJan02
    (l:List (List S×WickRecord S))
    (h:∀p∈l,p.2∈actualWickRecords p.1):
    word (l.flatMap Prod.fst)=
      (l.map (fun p=>p.2.sign)).prod • word (l.flatMap (fun p=>recordSlots p.2)):=by
  induction l with
  | nil=>simp [openProduct]
  | cons p l ih=>
    have hp:=actualSelectedRecordExteriorSignJan02 (signedBasis S) p.1 p.2 (h p (by simp))
    have ht:=ih (fun q hq=>h q (by simp [hq]))
    simp only [List.flatMap_cons,List.map_cons,List.prod_cons,←actualOpenProductAppendJan02]
    rw [hp,ht,smul_mul_assoc,mul_smul_comm,smul_smul]

/-- The complete paired endpoint words are even; they commute
past every actual surviving input word. -/
theorem actualSelectedPairListCommuteJan02(p:List (S×S))(w:List S):
    word (pairEndpoints p++w)=word (w++pairEndpoints p):=by
  induction p with
  | nil=>simp [pairEndpoints]
  | cons q p ih=>
    simp only [pairEndpoints,List.flatMap_cons,List.append_assoc]
    rw [←actualOpenProductAppendJan02,ih,actualOpenProductAppendJan02,
      ←List.append_assoc,actualPairOpenCommutesJan02,←List.append_assoc]

theorem actualSelectedRecordListGroupSlotsJan02(l:List (List S×WickRecord S)):
    word (l.flatMap (fun p=>recordSlots p.2))=
      word ((l.flatMap (fun p=>p.2.opens))++pairEndpoints (l.flatMap (fun p=>p.2.pairs))):=by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    simp only [List.flatMap_cons,recordSlots,pairEndpoints_append,List.append_assoc]
    rw [←actualOpenProductAppendJan02 _ (p.2.opens++pairEndpoints p.2.pairs),
      ih,actualOpenProductAppendJan02]
    simp only [List.append_assoc]
    rw [←List.append_assoc (pairEndpoints p.2.pairs),
      ←actualOpenProductAppendJan02,actualSelectedPairListCommuteJan02,
      actualOpenProductAppendJan02]

/-- Original order of pairs is not a sign-bearing choice:
each pair has two original slots. -/
theorem actualSelectedPairPermutationJan02(p q:List (S×S))(h:p.Perm q):
    word (pairEndpoints p)=word (pairEndpoints q):=by
  induction h with
  | nil=>rfl
  | cons a h ih=>
    simp only [pairEndpoints,List.flatMap_cons,←actualOpenProductAppendJan02]
    rw [ih]
  | swap a b l=>
    simp only [pairEndpoints,List.flatMap_cons,List.append_assoc]
    rw [←List.append_assoc,actualPairOpenCommutesJan02,List.append_assoc]
  | trans h₁ h₂ ih₁ ih₂=>exact ih₁.trans ih₂

/-- Actual selected record sign factorization. The two
shuffle scalars are the literal input and survivor exterior
permutation signs, each square one. All selected pair entries
are the same original positions. The cancellation is performed
on the distinct formal input-position basis. -/
theorem actualSelectedRecordComponentSignJan02
    (w:List S)(r:WickRecord S)(hr:r∈actualWickRecords w)(hw:w.Nodup)
    (l:List (List S×WickRecord S))
    (hl:∀p∈l,p.2∈actualWickRecords p.1)
    (eo ei:ℂ)(heo:eo*eo=1)
    (hInput:word w=ei • word (l.flatMap Prod.fst))
    (hOpen:word r.opens=eo • word (l.flatMap fun p=>p.2.opens))
    (hPair:r.pairs.Perm (l.flatMap fun p=>p.2.pairs)):
    r.sign=ei*eo*(l.map fun p=>p.2.sign).prod:=by
  let u:Ext:=word ((l.flatMap fun p=>p.2.opens)++pairEndpoints (l.flatMap fun p=>p.2.pairs))
  have hR:word w=r.sign*eo • u:=by
    rw [actualSelectedRecordExteriorSignJan02 (signedBasis S) w r hr]
    rw [actualOpenProductAppendJan02,hOpen,actualSelectedPairPermutationJan02 _ _ hPair,
      smul_mul_assoc,smul_smul,←actualOpenProductAppendJan02]
  have hL:word w=ei*(l.map fun p=>p.2.sign).prod • u:=by
    rw [hInput,actualSelectedRecordListFactorJan02 l hl,actualSelectedRecordListGroupSlotsJan02,
      smul_smul]
  have hU:coef w.toFinset u≠0:=by
    intro he
    apply actualSelectedDistinctWordCoeffNonzeroJan02 w hw
    rw [hL,map_smul,he,smul_zero]
  have heq:r.sign*eo=ei*(l.map fun p=>p.2.sign).prod:=by
    apply mul_right_cancel₀ hU
    have h:=congrArg (coef w.toFinset) (hR.symm.trans hL)
    simpa only [map_smul,smul_eq_mul] using h
  calc
    r.sign=(r.sign*eo)*eo:=by rw [mul_assoc,heo,mul_one]
    _=_:=by rw [heq]; ring

end XuGap.ActualWickOrderedRecords851
