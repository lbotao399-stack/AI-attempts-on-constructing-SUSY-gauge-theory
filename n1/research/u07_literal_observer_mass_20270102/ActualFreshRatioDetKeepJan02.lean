import ActualSelectedRatioOccurrence432
import ActualFirstWindowDeterminantNumericalRole432
import ActualOldRatioOriginalPhysicalChainLabels432
import ActualOrdinaryMeanDetColorJan02
import Mathlib.Data.List.OfFn

/-! Source candidate on the literal original physical labels. Complete
degree populations with all ordered nodes, no numeric zero filter, and
optional true chain-distance cut. A fresh source choice, not equality
to an arbitrary previously fitted subset. Actual physical translation
reindex/caps and complete emitter remain separate receipts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Finset
open scoped BigOperators

section Ratio
variable {G I : Type*} [Fintype G] [Fintype I]

def actualFreshRatioDegreeJan02 : RatioLabel G I → ℕ
  | .linear _ => 0
  | .quadratic _ _ _ l => l.length+1

def actualFreshRatioDegreeKeepJan02 (K : ℕ) : Finset (RatioLabel G I) := by
  classical
  exact (Finset.univ.image (fun i : I => RatioLabel.linear (G:=G) i)) ∪
    ((Finset.range K).biUnion fun k =>
      (Finset.univ : Finset (I × I × G × (Fin k → G))).image
        (fun p => RatioLabel.quadratic p.1 p.2.1 p.2.2.1 (List.ofFn p.2.2.2)))

theorem actualFreshRatioDegreeKeepMemJan02 (K : ℕ) (q : RatioLabel G I) :
    q ∈ actualFreshRatioDegreeKeepJan02 K ↔ actualFreshRatioDegreeJan02 q≤K := by
  classical
  constructor
  · intro h
    unfold actualFreshRatioDegreeKeepJan02 at h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      simp [actualFreshRatioDegreeJan02]
    · obtain ⟨k,hk,h⟩:=Finset.mem_biUnion.mp h
      obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h
      simpa [actualFreshRatioDegreeJan02] using Nat.succ_le_of_lt
        (Finset.mem_range.mp hk)
  · intro h
    unfold actualFreshRatioDegreeKeepJan02
    cases q with
    | linear i =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    | quadratic i j x l =>
      apply Finset.mem_union_right _
      apply Finset.mem_biUnion.mpr
      refine ⟨l.length,Finset.mem_range.mpr (Nat.lt_of_succ_le h),?_⟩
      exact Finset.mem_image.mpr ⟨(i,j,x,l.get),Finset.mem_univ _,by rw [List.ofFn_get]⟩

end Ratio

section Det
variable {E : Type*} [Fintype E]

def actualFreshDetDegreeJan02 : ActualFirstPhysicalDeterminantLabel432 E → ℕ
  | .localPair _ => 0
  | .windowTail _ _ _ k _ => k+1
  | .covarianceTail _ k _ => k+1

def actualFreshDetDegreeKeepJan02 (K : ℕ) :
    Finset (ActualFirstPhysicalDeterminantLabel432 E) := by
  classical
  exact (Finset.univ.image (fun e:E=>ActualFirstPhysicalDeterminantLabel432.localPair e)) ∪
    ((Finset.range K).biUnion fun k =>
      (Finset.univ : Finset (Bool × (E×Fin 3) × (E×Fin 3) × (Fin k→E×Fin 3))).image
        (fun p=>ActualFirstPhysicalDeterminantLabel432.windowTail p.1 p.2.1 p.2.2.1 k p.2.2.2)) ∪
    ((Finset.range K).biUnion fun k =>
      (Finset.univ : Finset ((E×Fin 3) × (Fin k→E×Fin 3))).image
        (fun p=>ActualFirstPhysicalDeterminantLabel432.covarianceTail p.1 k p.2))

theorem actualFreshDetDegreeKeepMemJan02 (K : ℕ)
    (q : ActualFirstPhysicalDeterminantLabel432 E) :
    q ∈ actualFreshDetDegreeKeepJan02 K ↔ actualFreshDetDegreeJan02 q≤K := by
  classical
  constructor
  · intro h
    unfold actualFreshDetDegreeKeepJan02 at h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp h
        simp [actualFreshDetDegreeJan02]
      · obtain ⟨k,hk,h⟩:=Finset.mem_biUnion.mp h
        obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h
        exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    · obtain ⟨k,hk,h⟩:=Finset.mem_biUnion.mp h
      obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h
      exact Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  · intro h
    unfold actualFreshDetDegreeKeepJan02
    cases q with
    | localPair e =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))
    | windowTail ref i x k w =>
      apply Finset.mem_union_left _
      apply Finset.mem_union_right _
      apply Finset.mem_biUnion.mpr
      exact ⟨k,Finset.mem_range.mpr (Nat.lt_of_succ_le h),
        Finset.mem_image.mpr ⟨(ref,i,x,w),Finset.mem_univ _,rfl⟩⟩
    | covarianceTail i k w =>
      apply Finset.mem_union_right _
      apply Finset.mem_biUnion.mpr
      exact ⟨k,Finset.mem_range.mpr (Nat.lt_of_succ_le h),
        Finset.mem_image.mpr ⟨(i,w),Finset.mem_univ _,rfl⟩⟩
end Det

/-- Keep every numbered successive physical column hop. This is
the original weighted shell metric (coarse parent distance in the
actual old native client), NOT total intrinsic path-support length. -/
def actualFreshOrderedDistanceJan02 {G : Type*} (d : G → G → ℝ) : List G → ℝ
  | [] => 0
  | [_] => 0
  | x::y::xs => d x y + actualFreshOrderedDistanceJan02 d (y::xs)

theorem actualFreshOrderedDistanceMapJan02 {G G' : Type*}
    (d : G→G→ℝ)(d' : G'→G'→ℝ)(e : G→G')
    (he : ∀ x y,d' (e x) (e y)=d x y) (l : List G) :
    actualFreshOrderedDistanceJan02 d' (l.map e)=actualFreshOrderedDistanceJan02 d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [actualFreshOrderedDistanceJan02,he,ih]

/-- Optional finite spatial cut on the original fully retained ratio
chain labels. Keep actual ordered full reads, repeated labels and both
endpoints, never filter an evaluated coefficient. -/
def actualFreshRatioGeomKeepJan02 {G I : Type*} [Fintype G] [Fintype I]
    (loc : I↪G)(d : G→G→ℝ)(K : ℕ)(R : ℝ) : Finset (RatioLabel G I) := by
  classical
  exact (actualFreshRatioDegreeKeepJan02 K).filter fun q =>
    actualFreshOrderedDistanceJan02 d (ratioFullReads loc q)≤R

/-- Both window signs and the rooted covariance trace keep their own
ordered labels; localPair has three colors grouped in its actual
numerical exponent and is not duplicated as individual color factors. -/
def actualFreshDetGeomKeepJan02 {E : Type*} [Fintype E]
    (d : E×Fin 3→E×Fin 3→ℝ)(K : ℕ)(R : ℝ) :
    Finset (ActualFirstPhysicalDeterminantLabel432 E) := by
  classical
  exact (actualFreshDetDegreeKeepJan02 K).filter fun q =>
    actualFreshOrderedDistanceJan02 d (actualFirstPhysicalDeterminantReads432 q)≤R

def actualFreshRatioRelabelJan02 {G G' I I' : Type*}
    (g : G→G')(i : I→I') : RatioLabel G I→RatioLabel G' I'
  | .linear x=>.linear (i x)
  | .quadratic a b x l=>.quadratic (i a) (i b) (g x) (l.map g)

theorem actualFreshRatioRelabelReadsJan02 {G G' I I' : Type*}
    (loc : I↪G)(loc' : I'↪G')(g : G→G')(i : I→I')
    (h : ∀x,loc' (i x)=g (loc x))(q : RatioLabel G I) :
    ratioFullReads loc' (actualFreshRatioRelabelJan02 g i q)=
      (ratioFullReads loc q).map g := by
  cases q <;> simp [actualFreshRatioRelabelJan02,ratioFullReads,h,List.map_append]

theorem actualFreshRatioGeomKeepTransportJan02 {G G' I I' : Type*}
    [Fintype G] [Fintype G'] [Fintype I] [Fintype I']
    (loc : I↪G)(loc' : I'↪G')(g : G→G')(i : I→I')
    (h : ∀x,loc' (i x)=g (loc x))(d : G→G→ℝ)(d' : G'→G'→ℝ)
    (hd : ∀x y,d' (g x) (g y)=d x y)(K : ℕ)(R : ℝ)(q : RatioLabel G I) :
    actualFreshRatioRelabelJan02 g i q ∈ actualFreshRatioGeomKeepJan02 loc' d' K R ↔
      q∈actualFreshRatioGeomKeepJan02 loc d K R := by
  classical
  have hdeg : actualFreshRatioDegreeJan02 (actualFreshRatioRelabelJan02 g i q) =
      actualFreshRatioDegreeJan02 q := by
    cases q <;> simp [actualFreshRatioDegreeJan02,actualFreshRatioRelabelJan02]
  simp only [actualFreshRatioGeomKeepJan02,Finset.mem_filter,
    actualFreshRatioDegreeKeepMemJan02,hdeg,actualFreshRatioRelabelReadsJan02 loc loc' g i h q,
    actualFreshOrderedDistanceMapJan02 d d' g hd]

def actualFreshDetRelabelJan02 {E E' : Type*}(e : E→E') :
    ActualFirstPhysicalDeterminantLabel432 E→ActualFirstPhysicalDeterminantLabel432 E'
  | .localPair x => .localPair (e x)
  | .windowTail ref i x k w => .windowTail ref (e i.1,i.2) (e x.1,x.2) k
      (fun j=>(e (w j).1,(w j).2))
  | .covarianceTail i k w => .covarianceTail (e i.1,i.2) k
      (fun j=>(e (w j).1,(w j).2))

theorem actualFreshDetRelabelReadsJan02 {E E' : Type*}(e : E→E')
    (q : ActualFirstPhysicalDeterminantLabel432 E) :
    actualFirstPhysicalDeterminantReads432 (actualFreshDetRelabelJan02 e q)=
      (actualFirstPhysicalDeterminantReads432 q).map (fun x=>(e x.1,x.2)) := by
  cases q <;> simp [actualFreshDetRelabelJan02,actualFirstPhysicalDeterminantReads432,
    actualFirstDeterminantRead432,List.map_append,List.map_ofFn,Function.comp_def]

theorem actualFreshDetGeomKeepTransportJan02 {E E' : Type*}[Fintype E][Fintype E']
    (e : E→E')(d : E×Fin 3→E×Fin 3→ℝ)(d' : E'×Fin 3→E'×Fin 3→ℝ)
    (hd : ∀x y,d' (e x.1,x.2) (e y.1,y.2)=d x y)(K : ℕ)(R : ℝ)
    (q : ActualFirstPhysicalDeterminantLabel432 E) :
    actualFreshDetRelabelJan02 e q∈actualFreshDetGeomKeepJan02 d' K R ↔
      q∈actualFreshDetGeomKeepJan02 d K R := by
  classical
  have hdeg : actualFreshDetDegreeJan02 (actualFreshDetRelabelJan02 e q) =
      actualFreshDetDegreeJan02 q := by
    cases q <;> rfl
  simp only [actualFreshDetGeomKeepJan02,Finset.mem_filter,
    actualFreshDetDegreeKeepMemJan02,hdeg,actualFreshDetRelabelReadsJan02,
    actualFreshOrderedDistanceMapJan02 d d' (fun x=>(e x.1,x.2)) hd]

end Step17Source.Occupied.Marked
