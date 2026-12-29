import XuGap.ActualStationaryRecursiveQueries948

/-! Query equality for actual finite branch tables, all eligibility tests,
candidate weights and their common denominator. No branch is discarded
before its predicate/weight has been included in the dependency set;
fixed outside draws are allowed as held arguments. -/
noncomputable section
namespace XuGap.ActualStationaryBranchQueries948
open scoped BigOperators
open XuGap.ActualStationaryRecursiveQueries948
variable {K V W Z I:Type*} [DecidableEq K]

def Reads (R:Finset K) (f:(K→V)→W):Prop:=
  ∀ x y,(∀ q∈R,x q=y q)→f x=f y

theorem reads_pair {Rf Rg:Finset K} {f:(K→V)→W} {g:(K→V)→Z}
    (hf:Reads Rf f) (hg:Reads Rg g):
    Reads (Rf∪Rg) (fun x=>(f x,g x)):=by
  intro x y h
  have a:=hf x y (fun q hq=>h q (Finset.mem_union_left _ hq))
  have b:=hg x y (fun q hq=>h q (Finset.mem_union_right _ hq))
  change (f x,g x)=(f y,g y)
  rw [a,b]

omit [DecidableEq K] in
theorem reads_post {R:Finset K} {f:(K→V)→W} (hf:Reads R f) (g:W→Z):
    Reads R (fun x=>g (f x)):=by
  intro x y h;exact congrArg g (hf x y h)

theorem reads_all {I:Type*} [Fintype I] [DecidableEq I]
    (R:I→Finset K) (f:I→(K→V)→W)
    (h:∀ i,Reads (R i) (f i)):
    Reads (Finset.univ.biUnion R) (fun x i=>f i x):=by
  intro x y hh
  funext i
  exact h i x y (fun q hq=>hh q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))

theorem reads_if {Rp Rf Rg:Finset K}
    {p:(K→V)→Bool} {f g:(K→V)→W}
    (hp:Reads Rp p) (hf:Reads Rf f) (hg:Reads Rg g):
    Reads (Rp∪Rf∪Rg) (fun x=>if p x then f x else g x):=by
  intro x y h
  have pp:=hp x y (fun q hq=>h q (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
  have ff:=hf x y (fun q hq=>h q (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have gg:=hg x y (fun q hq=>h q (Finset.mem_union_right _ hq))
  change (if p x then f x else g x)=(if p y then f y else g y)
  rw [pp,ff,gg]

variable {I:Type*} [Fintype I] [DecidableEq I]
/-- One exact normalization table, retaining every candidate's guard and weight. -/
def normalizedCandidates (p:I→Bool) (w:I→ℝ) (i:I):ℝ:=
  (if p i then w i else 0)/(∑ j:I,if p j then w j else 0)

theorem reads_normalized_candidates
    (Rp Rw:I→Finset K) (p:I→(K→V)→Bool) (w:I→(K→V)→ℝ)
    (hp:∀ i,Reads (Rp i) (p i)) (hw:∀ i,Reads (Rw i) (w i)):
    Reads ((Finset.univ.biUnion Rp)∪(Finset.univ.biUnion Rw))
      (fun x=>normalizedCandidates (fun i=>p i x) (fun i=>w i x)):=by
  have h:=reads_pair (reads_all Rp p hp) (reads_all Rw w hw)
  exact reads_post h (fun T:(I→Bool)×(I→ℝ)=>normalizedCandidates T.1 T.2)

theorem reads_selected_alternative
    (Rp Rw Rb:I→Finset K) (p:I→(K→V)→Bool) (w:I→(K→V)→ℝ)
    (b:I→(K→V)→W) (select:(I→Bool)→(I→ℝ)→I)
    (hp:∀ i,Reads (Rp i) (p i)) (hw:∀ i,Reads (Rw i) (w i))
    (hb:∀ i,Reads (Rb i) (b i)):
    Reads ((Finset.univ.biUnion Rp)∪(Finset.univ.biUnion Rw)∪(Finset.univ.biUnion Rb))
      (fun x=>b (select (fun i=>p i x) (fun i=>w i x)) x):=by
  have h:=reads_pair (reads_pair (reads_all Rp p hp) (reads_all Rw w hw))
    (reads_all Rb b hb)
  exact reads_post h (fun T:((I→Bool)×(I→ℝ))×(I→W)=>T.2 (select T.1.1 T.1.2))

end XuGap.ActualStationaryBranchQueries948
end
#print axioms XuGap.ActualStationaryBranchQueries948.reads_pair
#print axioms XuGap.ActualStationaryBranchQueries948.reads_post
#print axioms XuGap.ActualStationaryBranchQueries948.reads_all
#print axioms XuGap.ActualStationaryBranchQueries948.reads_if
#print axioms XuGap.ActualStationaryBranchQueries948.reads_normalized_candidates
#print axioms XuGap.ActualStationaryBranchQueries948.reads_selected_alternative

