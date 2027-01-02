import ActualOldOccupiedGasBankCore432
import OriginalActualCompletePathMatrix948
import OriginalActualWickAllOutputBound851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickGeneratedBase851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {G:Type}
abbrev ActualPostGraphKey (D:PathMatrix G G):=Σi:G,Σj:G,D.Path i j
abbrev ActualClosedScalarKey (SLog:PathMatrix G G):=Σi:G,SLog.Path i i
abbrev ActualStageExponentKey (D SLog:PathMatrix G G)(Old:Type):=Old⊕(ActualPostGraphKey D⊕ActualClosedScalarKey SLog)
abbrev ActualOldNativeEndLabel432(G:Type):=G⊕G
variable [Fintype G][DecidableEq G]
variable (D SLog:PathMatrix G G)
local instance b1PostGraphKeyFintype:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance b1PostClosedKeyFintype:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance b1PostGraphKeyDecEq:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance b1PostClosedKeyDecEq:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
def actualOldNativePostRoleOfKey432 (i:Key):Option (ActualPostGraphKey D⊕ActualClosedScalarKey SLog):=
  match i.1 with
  | .inr (.inr (.inr ⟨.inr (.inl r),_⟩))=>some (.inl r)
  | .inr (.inr (.inr ⟨.inr (.inr r),_⟩))=>some (.inr r)
  | _=>none
def actualOldNativePostScalar432(h:ℝ)(d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)(i:Key):ℂ:=
  match actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i with
  | some (.inl r)=>(h:ℂ)^2*d r.1 r.2.1 r.2.2
  | some (.inr r)=>s r.1 r.1 r.2
  | none=>1
def actualOldNativePostWordList432(i:Key):List (ActualOldNativeEndLabel432 G):=
  match actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i with
  | some (.inl r)=>[.inl r.1,.inr r.2.1]
  | _=>[]
def actualOldNativePostReadList432 {Read:Type}
    (rD:∀i j,D.Path i j→List Read)(rS:∀i j,SLog.Path i j→List Read)(i:Key):List Read:=
  match actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i with
  | some (.inl r)=>rD r.1 r.2.1 r.2.2
  | some (.inr r)=>rS r.1 r.1 r.2
  | none=>[]
theorem actualOldNativePostScalarReadEq432 {Read:Type}
    (rD:∀i j,D.Path i j→List Read)(rS:∀i j,SLog.Path i j→List Read)
    (d d':∀i j,D.Path i j→ℂ)(s s':∀i j,SLog.Path i j→ℂ)
    (agree:Read→Prop)
    (hd:∀i j p,(∀r∈rD i j p,agree r)→d i j p=d' i j p)
    (hs:∀i j p,(∀r∈rS i j p,agree r)→s i j p=s' i j p)
    (h:ℝ)(i:Key)(hr:∀r∈actualOldNativePostReadList432 D SLog mult Bset Kset O rD rS i,agree r):
    actualOldNativePostScalar432 D SLog mult Bset Kset O h d s i=
      actualOldNativePostScalar432 D SLog mult Bset Kset O h d' s' i:=by
  unfold actualOldNativePostScalar432 actualOldNativePostReadList432 at *
  cases hRole:actualOldNativePostRoleOfKey432 D SLog mult Bset Kset O i with
  | none=>simp [hRole]
  | some r=>
    cases r with
    | inl r=>
      simp only [hRole] at hr ⊢
      rw [hd _ _ _ hr]
    | inr r=>
      simp only [hRole] at hr ⊢
      exact hs _ _ _ hr
theorem actualOldNativePostRosterScalarReadEq432 {Read:Type}
    (rD:∀i j,D.Path i j→List Read)(rS:∀i j,SLog.Path i j→List Read)
    (d d':∀i j,D.Path i j→ℂ)(s s':∀i j,SLog.Path i j→ℂ)
    (agree:Read→Prop)
    (hd:∀i j p,(∀r∈rD i j p,agree r)→d i j p=d' i j p)
    (hs:∀i j p,(∀r∈rS i j p,agree r)→s i j p=s' i j p)
    (h:ℝ)(t:List Key)(hr:∀r∈t.flatMap (actualOldNativePostReadList432 D SLog mult Bset Kset O rD rS),agree r):
    (t.map (actualOldNativePostScalar432 D SLog mult Bset Kset O h d s)).prod=
      (t.map (actualOldNativePostScalar432 D SLog mult Bset Kset O h d' s')).prod:=by
  congr 1
  apply List.map_congr_left
  intro i hi
  apply actualOldNativePostScalarReadEq432 D SLog mult Bset Kset O rD rS d d' s s' agree hd hs h i
  intro r hr'
  exact hr r (List.mem_flatMap.mpr ⟨i,hi,hr'⟩)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePostScalarReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePostRosterScalarReadEq432
