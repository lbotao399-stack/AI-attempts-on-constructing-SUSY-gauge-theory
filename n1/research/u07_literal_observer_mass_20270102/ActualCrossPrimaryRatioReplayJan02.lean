import B7ActualOldOneUsedRatio432
import B7ActualOldRatioNestedGramRead432

/-! Actual original ratio coefficient across outer completions.
ratioFullReads is not enough: use the original complete
structural Gram-neighbor layer and full own windows at all
its physical columns. No whole inverse or equal global
matrix, no independent ratio normalization. Source candidate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open Matrix XuGap XuGap.ActualPrincipalGramSpectral851
open scoped BigOperators Matrix
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]
variable (A A':Matrix G G ℝ)(O:NativeWindowRoster G)(j j':G→ℝ)
variable (N: G→Finset G)
variable (P:Finset G)
variable (hA:∀i∈P,∀u∈O.patch i,∀v∈O.patch i,A u v=A' u v)
variable (hj:∀i∈P,∀u∈O.patch i,j u=j' u)

/-- Exact full identity-completed own-window inverse entry
on one true physical center, irrespective of other windows. -/
theorem actualRatioRtildeLocalJan02(i:G)(hi:i∈P)(u:ℝ)(x:G):
    actualRtilde A O u x i=actualRtilde A' O u x i:=by
  have hG:actualLocalGram A O u i=actualLocalGram A' O u i:=by
    ext a b
    simp [actualLocalGram,actualWindow,NativeWindowRoster.embed,hA i hi a a.property b b.property]
  unfold actualRtilde
  rw [hG]

theorem actualRatioFullMeanLocalJan02(i:G)(hi:i∈P):
    actualFullMean A O j i=actualFullMean A' O j' i:=by
  unfold actualFullMean
  simp only [Matrix.neg_mulVec,Pi.neg_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx:x∈O.patch i
  · rw [actualRatioRtildeLocalJan02 A A' O P hA i hi 0 x,hj i hi x hx]
  · simp [actualRtilde,hx]

theorem actualRatioSymCovLocalJan02(i k:G)(hi:i∈P)(hk:k∈P):
    actualSymCovariance A O i k=actualSymCovariance A' O i k:=by
  simp [actualSymCovariance,actualRatioRtildeLocalJan02 A A' O P hA i hi,
    actualRatioRtildeLocalJan02 A A' O P hA k hk]

/-- True structural neighbor roster is supplied by actual
actualOldAffineGramNeighborRoster432, which includes every
possible nonzero selected Gram entry and the identity diagonal.
In both completions outside THIS local union entries are zero. -/
variable (Q:Finset G)(hQP:Q⊆P)
variable (hOutside:∀q∈Q,∀k,k∉N q→A q k=0∧A' q k=0)
variable (hNeighbors:∀q∈Q,N q⊆P)
variable (hEntries:∀q∈Q,∀k∈N q,A q k=A' q k)

theorem actualRatioMeanResidualLocalJan02(q:G)(hq:q∈Q):
    (A*ᵥactualFullMean A O j+j) q=(A'*ᵥactualFullMean A' O j'+j') q:=by
  have he:(A*ᵥactualFullMean A O j) q=(A'*ᵥactualFullMean A' O j') q:=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk:k∈N q
    · rw [hEntries q hq k hk,actualRatioFullMeanLocalJan02 A A' O j j' P hA hj k (hNeighbors q hq hk)]
    · simp [(hOutside q hq k hk).1,(hOutside q hq k hk).2]
  simp only [Pi.add_apply,he,hj q (hQP hq) q (O.center q)]

/-- Each E=A Csym−1 factor uses only a true Gram left row
and own windows of its structural neighbors and its right
endpoint. The actual complete ordered path keeps all factors. -/
theorem actualRatioDefectLocalJan02(q k:G)(hq:q∈Q)(hk:k∈P):
    (A*actualSymCovariance A O-1) q k=(A'*actualSymCovariance A' O-1) q k:=by
  simp only [Matrix.sub_apply,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp:p∈N q
  · rw [hEntries q hq p hp,actualRatioSymCovLocalJan02 A A' O P hA p k (hNeighbors q hq hp) hk]
  · rw [(hOutside q hq p hp).1,(hOutside q hq p hp).2,zero_mul,zero_mul]

/-- The selected quadratic factorization preserves the exact
ordered full Gram/defect path including repeated intermediate
positions. Only its actual left positions need the one Gram
neighbor layer; terminal Gram has both endpoints registered. -/
theorem actualRatioChainReplayJan02(q k:G)(l:List G)
    (hq:q∈P)(hk:k∈P)(hl:∀x∈l,x∈P)
    (hleft:∀x∈(q::l).dropLast,x∈Q)
    (hterminal:A ((q::l).getLast (by simp)) k=A' ((q::l).getLast (by simp)) k):
    actualRatioChain A (A*actualSymCovariance A O-1) q k l=
      actualRatioChain A' (A'*actualSymCovariance A' O-1) q k l:=by
  induction l generalizing q with
  | nil=>simpa using hterminal
  | cons x xs ih=>
    have hx:x∈P:=hl x (by simp)
    have hqQ:q∈Q:=hleft q (by simp [List.dropLast_cons_cons])
    have htail:∀y∈(x::xs).dropLast,y∈Q:=fun y hy=>hleft y (by
      simp [List.dropLast_cons_cons,hy])
    rw [actualRatioChain,actualRatioChain,actualRatioDefectLocalJan02 A A' O N P hA Q
      hOutside hNeighbors hEntries q x hqQ hx,
      ih x hx (fun y hy=>hl y (by simp [hy])) htail (by
        simpa [List.getLast_cons (by simp : x::xs≠[])] using hterminal)]

section Selected
variable {I I':Type*}[Fintype I][DecidableEq I][Fintype I'][DecidableEq I']
variable (loc:I↪G)(loc':I'↪G)(z:I→ℝ)(z':I'→ℝ)(β:ℂ)(g:ℝ)

/-- Actual original Mayer ratio label, preserving concrete
ordered physical endpoint and intermediate coordinates, all
color indices and multiplicities (not merely their set).
The two selected endpoint values are the same trace z. -/
theorem actualCrossPrimaryRatioExponentJan02(q:RatioLabel G I)(q':RatioLabel G I')
    (hread:ratioFullReads loc q=ratioFullReads loc' q')
    (hz:((ratioEndpoints q).map fun i=>(z i:ℂ))=
      ((ratioEndpoints q').map fun i=>(z' i:ℂ)))
    (hall:∀x∈ratioFullReads loc q,x∈P)
    (hleft:∀x∈actualOldRatioLeftGramPositions432 loc q,x∈Q)
    (hterminal:match q with
      | .linear _=>True
      | .quadratic i k x l=>
        A ((loc i::x::l).getLast (by simp)) (loc k)=
          A' ((loc i::x::l).getLast (by simp)) (loc k)):
    ratioExponent A O j β g loc z q=ratioExponent A' O j' β g loc' z' q':=by
  unfold ratioExponent
  rw [hz]
  congr 1
  cases q with
  | linear i=>
    cases q' with
    | linear i'=>
      have he:loc i=loc' i':=by simpa [ratioFullReads] using hread
      simp only [ratioCoefficient,←he]
      rw [actualRatioMeanResidualLocalJan02 A A' O j j' N P hA hj Q hQP
        hOutside hNeighbors hEntries (loc i)
        (hleft _ (by simp [actualOldRatioLeftGramPositions432]))]
    | quadratic i' k' x' l'=>simp [ratioFullReads] at hread
  | quadratic i k x l=>
    cases q' with
    | linear i'=>simp [ratioFullReads] at hread
    | quadratic i' k' x' l'=>
      have hs:loc i=loc' i' ∧ x=x' ∧ l++[loc k]=l'++[loc' k']:=by
        simpa [ratioFullReads] using hread
      have hk:loc k=loc' k':=by
        have hh:=congrArg (fun a:List G=>a.getLast?) hs.2.2
        simpa using hh
      have hl:l=l':=by
        apply List.append_right_cancel (l₂:=[loc k])
        simpa [←hk] using hs.2.2
      simp only [ratioCoefficient]
      rw [←hs.1,←hk,←hs.2.1,←hl]
      exact congrArg (fun c:ℝ=>β*(g:ℂ)^2/2*(c:ℂ))
        (actualRatioChainReplayJan02 A A' O N P hA Q hOutside hNeighbors hEntries
          (loc i) (loc k) (x::l)
          (hall _ (by simp [ratioFullReads]))
          (hall _ (by simp [ratioFullReads]))
          (fun p hp=>hall p (by simpa [ratioFullReads] using hp))
          (fun p hp=>hleft p (by simpa [actualOldRatioLeftGramPositions432] using hp))
          hterminal)
end Selected

end
end Step17Source.Occupied.Marked
