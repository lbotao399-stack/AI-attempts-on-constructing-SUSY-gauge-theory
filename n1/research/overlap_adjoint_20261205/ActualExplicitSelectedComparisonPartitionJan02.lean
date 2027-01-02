import ActualExplicitGlobalComparisonComponentFactorJan02

/-! Source candidate: the actual comparison CAR product is stably
partitioned by genuine component membership, preserving the original
chronological order within each. Cross-component commutation is proved
on complete raw EVEN words, then the exact original symbol map splits
by disjoint raw physical coordinate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra
open XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {F:Type*}[DecidableEq F][Fintype F][LinearOrder F]
local notation "S" => SignedSlot F
local notation "CAR" => ActualComparisonClifford F
local notation "car" => actualComparisonCARWord (F:=F)
local notation "letter" => fun i:S=>ι (actualComparisonQuadratic (F:=F)) (signedBasis S i)

theorem actualSelectedComparisonCARAppendJan02(a b:List S):
    car (a++b)=car a*car b:=by
  induction a with
  | nil=>simp [actualComparisonCARWord]
  | cons i a ih=>simp [actualComparisonCARWord,ih,mul_assoc]

theorem actualSelectedComparisonCARLetterSwapJan02(i j:S)
    (h:actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j):
    letter i*letter j= -(letter j*letter i):=by
  have hh:=actualComparisonCAR_pair i j
  rw [actualExplicitComparisonHalfCARZeroJan02 i j h,
    actualExplicitComparisonHalfCARZeroJan02 j i h.symm,zero_add,map_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

/-- Move a generator through an actual even raw word by
successive two-letter blocks. Each swap contributes a minus twice. -/
theorem actualSelectedComparisonCARMoveEvenJan02(i:S)(w:List S)
    (he:Even w.length)
    (h:∀j∈w,actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j):
    letter i*car w=car w*letter i:=by
  induction w using List.twoStepInduction with
  | nil=>simp [actualComparisonCARWord]
  | singleton j=>simp at he
  | cons_cons j k w ih=>
    have hj:=actualSelectedComparisonCARLetterSwapJan02 i j (h j (by simp))
    have hk:=actualSelectedComparisonCARLetterSwapJan02 i k (h k (by simp))
    have hew:Even w.length:=by simpa [Nat.even_add] using he
    have hw:=ih hew (fun a ha=>h a (by simp [ha]))
    simp only [actualComparisonCARWord]
    calc
      _=-(letter j*(letter i*(letter k*car w))):=by rw [←mul_assoc,hj,neg_mul,mul_assoc]
      _=letter j*(letter k*(letter i*car w)):=by
        rw [←mul_assoc (letter i),hk,neg_mul,mul_assoc,mul_neg,neg_neg]
      _=_:=by rw [hw]; simp [mul_assoc]

/-- Commutation of original even regional CAR blocks on disjoint
raw modes. No numerical covariance separation. -/
theorem actualSelectedComparisonCAREvenCommuteJan02(a b:List S)
    (ha:Even a.length)
    (hc:∀i∈a,∀j∈b,actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j):
    Commute (car a) (car b):=by
  show car a*car b=car b*car a
  induction b with
  | nil=>simp [actualComparisonCARWord]
  | cons j b ih=>
    have hj:=actualSelectedComparisonCARMoveEvenJan02 j a ha
      (fun i hi=>(hc i hi j (by simp)).symm)
    have hh:=ih (fun i hi k hk=>hc i hi k (by simp [hk]))
    simp only [actualComparisonCARWord]
    rw [←mul_assoc,←hj,mul_assoc,hh,←mul_assoc]

/-- Generic stable partition of literal ordered products, proved
without treating all factors as commutative. -/
theorem actualSelectedStablePartitionProdJan02 {A R:Type*}[Monoid R]
    (P:A→Bool)(f:A→R)(l:List A)
    (h:∀a∈l,∀b∈l,P a=false→P b=true→Commute (f a) (f b)):
    (l.map f).prod=((l.filter P).map f).prod*((l.filter (fun a=>!P a)).map f).prod:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have ht:=ih (fun x hx y hy=>h x (by simp [hx]) y (by simp [hy]))
    cases hp:P a
    · have ha:Commute (f a) (((l.filter P).map f).prod):=by
        apply Commute.list_prod_right
        intro x hx
        obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hx
        exact h a (by simp) b (by simp [(List.mem_filter.mp hb).1]) hp (List.mem_filter.mp hb).2
      simp only [List.map_cons,List.prod_cons,List.filter_cons,hp,Bool.false_eq_true,
        ↓reduceIte,Bool.not_false]
      rw [ht,←mul_assoc,ha.eq,mul_assoc]
    · simp only [List.map_cons,List.prod_cons,List.filter_cons,hp,Bool.not_true,
        ↓reduceIte,Bool.false_eq_true]
      rw [ht,mul_assoc]

variable {A:Type*}(word:A→List S)(P:A→Bool)(l:List A)
variable (hEven:∀a∈l,Even (word a).length)
variable (hCross:∀a∈l,∀b∈l,P a=false→P b=true→
    ∀i∈word a,∀j∈word b,actualOldComparisonUnderlyingCoord432 i≠actualOldComparisonUnderlyingCoord432 j)

theorem actualSelectedComparisonCARListJan02 (u:List A):
    car (u.flatMap word)=(u.map (fun a=>car (word a))).prod:=by
  induction u with
  | nil=>rfl
  | cons a u ih=>simp [actualSelectedComparisonCARAppendJan02,ih]

/-- Exact original comparison symbol stably split into the actual
two complementary component blocks. Iterate on the actual finite
component list, never reordering the raw letters within a component. -/
theorem actualSelectedComparisonPartitionJan02:
    actualComparisonCanonicalSymbol (l.flatMap word)=
      actualComparisonCanonicalSymbol ((l.filter P).flatMap word)*
      actualComparisonCanonicalSymbol ((l.filter (fun a=>!P a)).flatMap word):=by
  have hcar:car (l.flatMap word)=
      car (((l.filter P).flatMap word)++((l.filter (fun a=>!P a)).flatMap word)):=by
    rw [actualSelectedComparisonCARAppendJan02]
    simp_rw [actualSelectedComparisonCARListJan02]
    exact actualSelectedStablePartitionProdJan02 P (fun a=>car (word a)) l
      (fun a ha b hb hp hq=>actualSelectedComparisonCAREvenCommuteJan02
        _ _ (hEven a ha) (hCross a ha b hb hp hq))
  unfold actualComparisonCanonicalSymbol
  rw [hcar]
  change actualComparisonCanonicalSymbol _=_
  apply actualExplicitComparisonSeparatedSymbolJan02
  intro i hi j hj
  obtain ⟨a,ha,hi⟩:=List.mem_flatMap.mp hi
  obtain ⟨b,hb,hj⟩:=List.mem_flatMap.mp hj
  obtain ⟨ha0,ha1⟩:=List.mem_filter.mp ha
  obtain ⟨hb0,hb1⟩:=List.mem_filter.mp hb
  exact (hCross b hb0 a ha0 (by simpa using hb1) ha1 j hj i hi).symm

end Step17Source.Occupied.Marked
