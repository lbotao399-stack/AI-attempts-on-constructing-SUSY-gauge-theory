import ActualOldRawP3Paths432
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {f:Type}[Fintype f][DecidableEq f]
theorem rawP3RemovalCoeffRead432 (Pm P:PathMatrix f f)(i j:f)(p:(actualRemovalPath Pm P).Path (.inl i) j):
 (actualRemovalPath Pm P).coef (.inl i) j p=Pm.coef i j p:=rfl
theorem rawP3CreationCoeffZero432 (Pp J Pc:PathMatrix f f)(i j:f)
 (h:∀t,∀p:Pp.Path i t,Pp.coef i t p=0)(p:(actualCreationPath Pp J Pc).Path j (.inl i)):
 (actualCreationPath Pp J Pc).coef j (.inl i) p=0:=by
 change (Σ t:f,Pp.Path i t × J.Path t j) at p
 rcases p with ⟨t,pP,pJ⟩
 change Pp.coef i t pP*J.coef t j pJ=0
 rw [h t pP,zero_mul]

theorem rawP3OrderedPairCoeffZero432(Pp J Pc Pm P M Mc:PathMatrix f f)(i j:f)
 (h:(∀u,(∀p:Pm.Path i u,Pm.coef i u p=0)∧(∀p:Pm.Path j u,Pm.coef j u p=0)) ∨
    (∀u,(∀p:Pp.Path i u,Pp.coef i u p=0)∧(∀p:Pp.Path j u,Pp.coef j u p=0)))
 (p:(actualContinuedPairPath Pp J Pc Pm P M Mc).Path (.inl i) (.inl j)):
 (actualContinuedPairPath Pp J Pc Pm P M Mc).coef (.inl i) (.inl j) p=0:=by
 let Y:=actualRemovalPath Pm P
 let X:=actualCreationPath Pp J Pc
 let W:=orderedPath Y M Mc X
 have hz(K:PathMatrix f f)(a b:f)(ha:a=i∨a=j)(hb:b=i∨b=j)
   (p:(mulPath (mulPath Y K) X).Path (.inl a) (.inl b)):
   (mulPath (mulPath Y K) X).coef (.inl a) (.inl b) p=0:=by
   change (Σ v:f,(Σ u:f,Y.Path (.inl a) u × K.Path u v) × X.Path v (.inl b)) at p
   rcases p with ⟨v,⟨⟨u,pY,pK⟩,pX⟩⟩
   change Y.coef (.inl a) u pY*K.coef u v pK*X.coef v (.inl b) pX=0
   rcases h with h|h
   · have hy:Y.coef (.inl a) u pY=0:=by
       change Pm.coef a u pY=0
       rcases ha with rfl|rfl
       · exact (h u).1 pY
       · exact (h u).2 pY
     rw [hy,zero_mul,zero_mul]
   · have hbRow:∀t,∀p:Pp.Path b t,Pp.coef b t p=0:=by
       intro t pp
       rcases hb with rfl|rfl
       · exact (h t).1 pp
       · exact (h t).2 pp
     have hx:X.coef v (.inl b) pX=0:=rawP3CreationCoeffZero432 Pp J Pc b v hbRow pX
     rw [hx,mul_zero]
 have hW(a b:f)(ha:a=i∨a=j)(hb:b=i∨b=j)(q:W.Path (.inl a) (.inl b)):
   W.coef (.inl a) (.inl b) q=0:=by
   change Sum ((mulPath (mulPath Y M) X).Path (.inl b) (.inl a)) ((mulPath (mulPath Y Mc) X).Path (.inl a) (.inl b)) at q
   cases q with
   | inl q=> exact hz M b a hb ha q
   | inr q=> exact hz Mc a b ha hb q
 revert p
 change ∀p:(chooseSource actualSide W (.inl i) (.inl j)).Path (.inl i) (.inl j), (chooseSource actualSide W (.inl i) (.inl j)).coef (.inl i) (.inl j) p=0
 have hs:chooseSource actualSide W (.inl i) (.inl j)=antiPath W:=by simp [chooseSource,actualSide]
 rw [hs]
 intro p
 change Sum (W.Path (.inl i) (.inl j)) (W.Path (.inl j) (.inl i)) at p
 cases p with
 | inl p=>
   change (1/2:ℂ)*W.coef (.inl i) (.inl j) p=0
   rw [hW i j (Or.inl rfl) (Or.inr rfl),mul_zero]
 | inr p=>
   change (-1/2:ℂ)*W.coef (.inl j) (.inl i) p=0
   rw [hW j i (Or.inr rfl) (Or.inl rfl),mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawP3RemovalCoeffRead432
#print axioms Step17Source.Occupied.Marked.rawP3CreationCoeffZero432
#print axioms Step17Source.Occupied.Marked.rawP3OrderedPairCoeffZero432
