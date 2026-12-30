import OriginalActualWickTablePolynomial851
import OriginalActualWickRecordCoverage851
import Mathlib.Tactic

/-! The primary h weight is a per exterior-letter weight. For an
actual fixed target coefficient, the normalized pair price h^-2
per contraction is exactly h^(target slots)/h^(input slots) of the
original unscaled signed Wick coefficient. Collision/wrong degree
are genuine zero of the exterior basis read, not a grading assumption. -/
namespace XuGap.ActualWickLetterWeight851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
noncomputable section
variable {S Out:Type*}[DecidableEq S][LinearOrder Out]

omit [DecidableEq S] in
theorem actualPairEndpointsLength (ps:List (S×S)):
    (pairEndpoints ps).length=2*ps.length:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp [pairEndpoints,List.flatMap_cons]
    omega

omit [DecidableEq S] in
theorem actualWickRecordLength (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w):
    w.length=t.opens.length+2*t.pairs.length:=by
  rw [←(actualWickRecordSlots w t ht).length_eq,recordSlots,List.length_append,actualPairEndpointsLength]

omit [DecidableEq S] [LinearOrder Out] in
theorem actualOpenPathLength (O:S→List Out)(w:List S):
    ∀ q∈actualOpenPaths O w,q.length=w.length:=by
  induction w with
  | nil=>intro q hq; simp [actualOpenPaths] at hq; subst q; rfl
  | cons i w ih=>
    intro q hq
    obtain ⟨p,_,hq⟩:=List.mem_flatMap.mp hq
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hq
    simp [ih z hz]

theorem actualCanonicalCoefficientWrongDegree (w:List Out)(target:Finset Out)
    (hdeg:w.length≠target.card):
    actualOutputCoefficient target (openProduct (signedBasis Out) w)=0:=by
  classical
  rw [actualCanonicalCoefficient]
  cases h:actualCanonicalOpen w with
  | none=>rfl
  | some q=>
    rcases q with ⟨a,v⟩
    have hd:=actualCanonicalOpenData w a v h
    have hne:v.toFinset≠target:=by
      intro he
      have hn:v.Nodup:=hd.2.2.imp (fun h=>ne_of_lt h)
      have hc:v.toFinset.card=v.length:=List.toFinset_card_of_nodup hn
      rw [he,hd.2.1.length_eq] at hc
      exact hdeg hc.symm
    simp [hne]

omit [DecidableEq S] in
theorem actualRecordPolynomialWrongDegree (O:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)
    (t:WickRecord S)(target:Finset Out)(hdeg:t.opens.length≠target.card):
    actualRecordTablePolynomial O a c t target=0:=by
  unfold actualRecordTablePolynomial
  have hsum:((actualOpenPaths O t.opens).map (fun q=>actualTableTerm a q target)).sum=0:=by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hv
    unfold actualTableTerm
    rw [actualCanonicalCoefficientWrongDegree _ _ (by
      simpa [actualOpenPathWord,actualOpenPathLength O t.opens q hq] using hdeg),mul_zero]
  rw [hsum,mul_zero]

omit [DecidableEq S] in
theorem actualPairProductScaled (c:S→S→ℂ)(h:ℂ)(p:List (S×S)):
    pairProduct (fun i j=>c i j/h^2) p=pairProduct c p/(h^2)^p.length:=by
  induction p with
  | nil=>simp [pairProduct]
  | cons q p ih=>
    change (c q.1 q.2/h^2)*pairProduct (fun i j=>c i j/h^2) p=
      (c q.1 q.2*pairProduct c p)/(h^2)^(p.length+1)
    rw [ih,div_mul_div_comm,pow_succ (h^2) p.length,mul_comm (h^2)]

omit [DecidableEq S] in
theorem actualRecordLetterWeight (O:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)
    (w:List S)(t:WickRecord S)(ht:t∈actualWickRecords w)(target:Finset Out)
    (h:ℂ)(hh:h≠0):
    h^w.length*actualRecordTablePolynomial O a (fun i j=>c i j/h^2) t target=
      h^target.card*actualRecordTablePolynomial O a c t target:=by
  by_cases hd:t.opens.length=target.card
  · have hl:=actualWickRecordLength w t ht
    unfold actualRecordTablePolynomial
    rw [actualPairProductScaled,hl,hd,pow_add,pow_mul]
    field_simp [hh]
  · rw [actualRecordPolynomialWrongDegree O a _ t target hd,actualRecordPolynomialWrongDegree O a c t target hd]
    ring

theorem actualTableLetterWeight (O:S→List Out)(a:S→Out→ℂ)(c:S→S→ℂ)(w:List S)
    (target:Finset Out)(h:ℂ)(hh:h≠0):
    h^w.length*actualTableRead O a (fun i j=>c i j/h^2) w target=
      h^target.card*actualTableRead O a c w target:=by
  rw [actualTablePolynomialExact,actualTablePolynomialExact]
  rw [←List.sum_map_mul_left,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact actualRecordLetterWeight O a c w t ht target h hh

end
end XuGap.ActualWickLetterWeight851
#print axioms XuGap.ActualWickLetterWeight851.actualPairEndpointsLength
#print axioms XuGap.ActualWickLetterWeight851.actualWickRecordLength
#print axioms XuGap.ActualWickLetterWeight851.actualOpenPathLength
#print axioms XuGap.ActualWickLetterWeight851.actualCanonicalCoefficientWrongDegree
#print axioms XuGap.ActualWickLetterWeight851.actualRecordPolynomialWrongDegree
#print axioms XuGap.ActualWickLetterWeight851.actualPairProductScaled
#print axioms XuGap.ActualWickLetterWeight851.actualRecordLetterWeight
#print axioms XuGap.ActualWickLetterWeight851.actualTableLetterWeight
