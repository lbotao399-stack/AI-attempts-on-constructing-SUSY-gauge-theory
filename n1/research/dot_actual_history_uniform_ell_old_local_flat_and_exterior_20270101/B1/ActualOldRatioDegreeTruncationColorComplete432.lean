import ActualOldSignedRatioOriginalLinearFiberMayerMove432

/-! A genuine cofinal finite structural truncation of the
original RatioLabel: ALL active endpoint choices, all ordered
full-column list labels of bounded length, including zeros.
No numerical filter; every physical color fiber is complete.
Original optional expansion then selects each label at most
once; physical same-observer admission still separate.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]

def actualOldRatioRestLength432:RatioLabel G I→ℕ
  | .linear _=>0
  | .quadratic _ _ _ l=>l.length

abbrev ActualOldRatioDegreeRoster432(H:ℕ):Type:=
  I⊕(Σ n:Fin(H+1),I×I×G×(Fin n.val→G))

def actualOldRatioDegreeRosterLabel432(H:ℕ):
    ActualOldRatioDegreeRoster432 (G:=G)(I:=I) H→RatioLabel G I
  | .inl i=>.linear i
  | .inr ⟨_,i,j,x,l⟩=>.quadratic i j x (List.ofFn l)

theorem actualOldRatioDegreeRosterLabelLength432(H:ℕ)
    (a:ActualOldRatioDegreeRoster432 (G:=G)(I:=I) H):
    actualOldRatioRestLength432 (actualOldRatioDegreeRosterLabel432 H a)≤H:=by
  rcases a with i|⟨n,i,j,x,l⟩
  · simp [actualOldRatioDegreeRosterLabel432,actualOldRatioRestLength432]
  · simpa [actualOldRatioDegreeRosterLabel432,actualOldRatioRestLength432] using Nat.le_of_lt_succ n.isLt

theorem actualOldRatioDegreeRosterLabelInj432(H:ℕ):
    Function.Injective (actualOldRatioDegreeRosterLabel432 (G:=G)(I:=I) H):=by
  rintro (i|⟨n,i,j,x,l⟩) (i'|⟨n',i',j',x',l'⟩) he
  · simpa [actualOldRatioDegreeRosterLabel432] using he
  · simp [actualOldRatioDegreeRosterLabel432] at he
  · simp [actualOldRatioDegreeRosterLabel432] at he
  · have h':i=i'∧j=j'∧x=x'∧List.ofFn l=List.ofFn l':=by
      simpa [actualOldRatioDegreeRosterLabel432] using he
    rcases h' with ⟨rfl,rfl,rfl,hlist⟩
    have hn:n=n':=Fin.ext (by simpa using congrArg List.length hlist)
    subst n'
    have hl:l=l':=by
      funext k
      have h:=congrArg (fun p:List G=>p[k.val]?) hlist
      simpa [List.getElem?_ofFn,k.isLt] using h
    subst l'
    rfl

theorem actualOldRatioDegreeRosterLabelSurj432(H:ℕ)(a:RatioLabel G I)
    (ha:actualOldRatioRestLength432 a≤H):
    ∃b:ActualOldRatioDegreeRoster432 (G:=G)(I:=I) H,
      actualOldRatioDegreeRosterLabel432 H b=a:=by
  cases a with
  | linear i=>exact ⟨.inl i,rfl⟩
  | quadratic i j x l=>
    exact ⟨.inr ⟨⟨l.length,Nat.lt_succ_of_le ha⟩,i,j,x,l.get⟩,
      by simp [actualOldRatioDegreeRosterLabel432]⟩

def actualOldRatioDegreeRosterEquiv432(H:ℕ):
    ActualOldRatioDegreeRoster432 (G:=G)(I:=I) H≃
      {a:RatioLabel G I//actualOldRatioRestLength432 a≤H}:=
  Equiv.ofBijective
    (fun a=>⟨actualOldRatioDegreeRosterLabel432 H a,actualOldRatioDegreeRosterLabelLength432 H a⟩)
    ⟨fun a b he=>actualOldRatioDegreeRosterLabelInj432 H (congrArg Subtype.val he),
      fun a=>by
        obtain ⟨b,hb⟩:=actualOldRatioDegreeRosterLabelSurj432 H a.val a.property
        exact ⟨b,Subtype.ext hb⟩⟩

/-- Every original countable label lies in a finite stage.
No coefficient inspection or support-dependent finite crop. -/
theorem actualOldRatioDegreeRosterCofinal432(a:RatioLabel G I):
    ∃H,∃b:ActualOldRatioDegreeRoster432 (G:=G)(I:=I) H,
      actualOldRatioDegreeRosterLabel432 H b=a:=
  ⟨actualOldRatioRestLength432 a,actualOldRatioDegreeRosterLabelSurj432 _ a le_rfl⟩

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (loc:I↪Col)

/-- True physical ordered word fixes the length of the actual
quadratic rest list; hence every color assignment is retained
at the very same degree stage. -/
theorem actualOldRatioDegreePhysicalKeyLength432(a b:RatioLabel Col I)
    (h:actualOldRatioPhysicalChainKey432 loc a=actualOldRatioPhysicalChainKey432 loc b):
    actualOldRatioRestLength432 a=actualOldRatioRestLength432 b:=by
  cases a <;> cases b <;> simp_all [actualOldRatioPhysicalChainKey432,actualOldRatioRestLength432]
  rename_i i j x l i' j' x' l'
  have he:l.map Prod.fst=l'.map Prod.fst:=by simpa using h
  simpa using congrArg List.length he

theorem actualOldRatioDegreePhysicalFiberComplete432(H:ℕ)(a b:RatioLabel Col I)
    (ha:actualOldRatioRestLength432 a≤H)
    (h:actualOldRatioPhysicalChainKey432 loc b=actualOldRatioPhysicalChainKey432 loc a):
    ∃v:ActualOldRatioDegreeRoster432 (G:=Col)(I:=I) H,
      actualOldRatioDegreeRosterLabel432 H v=b:=
  actualOldRatioDegreeRosterLabelSurj432 H b
    ((actualOldRatioDegreePhysicalKeyLength432 loc b a h).symm ▸ ha)

end
end Step17Source.Occupied.Marked
