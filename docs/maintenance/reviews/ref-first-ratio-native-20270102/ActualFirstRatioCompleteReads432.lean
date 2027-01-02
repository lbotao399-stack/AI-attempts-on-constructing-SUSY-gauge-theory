import ActualFirstHeldRatioPhysical432

/-! Literal structural Gram column potentials and row read
packets from same true first copied producer. Exact possible
ratio supports, not numerical nonzero filters. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open Matrix
open scoped Classical BigOperators Matrix
variable {N:ℕ+}{I R Read:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
local notation "G" => Link (N*2).val×Fin 3
local notation "O" => actualFirstRatioWindows432 A
local notation "Qfull" => fullSelectedGram A.w A.rows
variable (potential:R→Finset G)(rowRead:R→Finset Read)
variable (coordRead:G→Finset Read)(windowMeta:G→Finset Read)

def actualFirstRatioNeighbor432(i:G):Finset G:=
  insert i ((Finset.univ.filter fun a=>i∈potential a).biUnion potential)

def actualFirstRatioGramRead432(i j:G):Finset Read:=
  coordRead i∪coordRead j∪
    ((Finset.univ.filter fun a=>i∈potential a∧j∈potential a).biUnion rowRead)

def actualFirstRatioSourceRead432(i:G):Finset Read:=
  coordRead i∪((Finset.univ.filter fun a=>i∈potential a).biUnion rowRead)

def actualFirstRatioWindowRead432(i:G):Finset Read:=
  windowMeta i∪((O.patch i).biUnion coordRead)∪
    ((Finset.univ.filter fun a=>¬Disjoint (potential a) (O.patch i)).biUnion rowRead)

/-- Mean/source keep all actual crossing rows including
frozen offsets of a row outside the window. -/
def actualFirstRatioLinearRead432(i:G):Finset Read:=
  actualFirstRatioSourceRead432 potential rowRead coordRead i∪
    (actualFirstRatioNeighbor432 potential i).biUnion (fun k=>
      actualFirstRatioGramRead432 potential rowRead coordRead i k∪
      actualFirstRatioWindowRead432 A potential rowRead coordRead windowMeta k)

/-- Exact structural nonzero possibility for E=ACsym-I.
Do not apply the nonsymmetric Eu own-window zero here. -/
def actualFirstRatioDefectPossible432(i j:G):Prop:=
  i=j∨∃k∈actualFirstRatioNeighbor432 potential i,
    k∈O.patch j∨j∈O.patch k

def actualFirstRatioDefectRead432(i j:G):Finset Read:=
  coordRead i∪coordRead j∪
    (actualFirstRatioNeighbor432 potential i).biUnion (fun k=>
      actualFirstRatioGramRead432 potential rowRead coordRead i k∪
      actualFirstRatioWindowRead432 A potential rowRead coordRead windowMeta j∪
      actualFirstRatioWindowRead432 A potential rowRead coordRead windowMeta k)

def actualFirstRatioOrderedRead432(i j:G):List G→Finset Read
  | []=>actualFirstRatioGramRead432 potential rowRead coordRead i j
  | k::ks=>actualFirstRatioDefectRead432 A potential rowRead coordRead windowMeta i k∪
      actualFirstRatioOrderedRead432 k j ks

def actualFirstRatioCompleteRead432:RatioLabel G A.used→Finset Read
  | .linear i=>actualFirstRatioLinearRead432 A potential rowRead coordRead windowMeta
      (actualFirstRatioUsedLoc432 A i)
  | .quadratic i j k l=>actualFirstRatioOrderedRead432 A potential rowRead coordRead windowMeta
      (actualFirstRatioUsedLoc432 A i) (actualFirstRatioUsedLoc432 A j) (k::l)

/-- Direct structural zero of full selected Gram, based on
actual physical potential, not numerical support selection. -/
theorem actualFirstRatioGramOutside432(i j:G)
    (hzero:∀a q,q∉potential a→A.rows.L a q=0)
    (h:j∉actualFirstRatioNeighbor432 potential i):Qfull i j=0:=by
  classical
  have hn:j≠i:=by intro he;apply h; simp [actualFirstRatioNeighbor432,he]
  unfold fullSelectedGram
  have hsum:(∑a:R,A.w.coeff A.rows a i*A.w.coeff A.rows a j)=0:=by
    apply Finset.sum_eq_zero
    intro a _
    by_cases hi:i∈potential a
    · have hj:j∉potential a:=by
        intro hj; apply h; apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hj⟩
      simp [Windows.coeff,hzero a j hj]
    · simp [Windows.coeff,hzero a i hi]
  rw [hsum]
  simp [Ne.symm hn]

theorem actualFirstRatioDefectImpossibleZero432(i j:G)
    (hzero:∀a q,q∉potential a→A.rows.L a q=0)
    (h:¬actualFirstRatioDefectPossible432 A potential i j):
    (Qfull*actualSymCovariance Qfull O-1) i j=0:=by
  classical
  have hn:i≠j:=fun eq=>h (Or.inl eq)
  have hs:(Qfull*actualSymCovariance Qfull O) i j=0:=by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk:k∈actualFirstRatioNeighbor432 potential i
    · have hkj:k∉O.patch j:=fun hz=>h (Or.inr ⟨k,hk,Or.inl hz⟩)
      have hjk:j∉O.patch k:=fun hz=>h (Or.inr ⟨k,hk,Or.inr hz⟩)
      have hc:actualSymCovariance Qfull O k j=0:=by
        unfold actualSymCovariance
        simp [actualExteriorColumn Qfull O 0 j k hkj,
          actualExteriorColumn Qfull O 0 k j hjk]
      rw [hc,mul_zero]
    · rw [actualFirstRatioGramOutside432 A potential i k hzero hk,zero_mul]
  rw [Matrix.sub_apply,hs]
  simp [hn]

end Step17Source.Occupied.Marked
