import OriginalActualWickRecordCoverage851
import OriginalActualRectangularThreeListContraction948
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Regions §2: exact absolute open/contract record budget for the literal
original Wick record list. Uses actual slot coverage and the order of
the donor's suffix recursion, not an arbitrary matching-count bound.
No assertion of the path-decorated analytic row supplier is made. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickRecordCoverage851
namespace Step17Prep.OriginalMarked
variable {S : Type*}

/-- Positive contracted pair costs. They may be actual weighted complete
path sums, or just entry norms of the literal continued matrix. -/
def pairBudget (P : S→S→ℝ) (ps : List (S×S)) : ℝ :=
  (ps.map fun p=>P p.1 p.2).prod

/-- Every surviving open slot contributes its own positive row price.
The donor's record sign has norm one, so does not appear here. -/
def recordBudget (P : S→S→ℝ) (A : S→ℝ) (r : WickRecord S) : ℝ :=
  (r.opens.map A).prod*pairBudget P r.pairs

def wordBudget (P : S→S→ℝ) (A : S→ℝ) (w : List S) : ℝ :=
  ((actualWickRecords w).map (recordBudget P A)).sum

/-- Temporarily inflate all open prices to one common positive q.
The one-slot recursion can then charge a paired sender by B/q; its
acceptor's reserve q is removed exactly once. -/
def uniformRecordBudget (P : S→S→ℝ) (q : ℝ) (r : WickRecord S) : ℝ :=
  q^r.opens.length*pairBudget P r.pairs

def uniformWordBudget (P : S→S→ℝ) (q : ℝ) (w : List S) : ℝ :=
  ((actualWickRecords w).map (uniformRecordBudget P q)).sum

theorem pairBudget_append (P : S→S→ℝ) (p q : List (S×S)) :
    pairBudget P (p++q)=pairBudget P p*pairBudget P q := by
  simp [pairBudget,List.prod_append]

theorem pairBudget_nonneg (P : S→S→ℝ) (hP : ∀i j,0≤P i j) (ps : List (S×S)) :
    0≤pairBudget P ps := by
  unfold pairBudget
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact hP _ _

theorem uniformRecordBudget_nonneg (P : S→S→ℝ) (hP : ∀i j,0≤P i j)
    (q : ℝ) (hq : 0≤q) (r : WickRecord S) : 0≤uniformRecordBudget P q r :=
  mul_nonneg (pow_nonneg hq _) (pairBudget_nonneg P hP _)

private theorem map_sum_mul_left {T : Type*} (w : List T) (q : ℝ) (f : T→ℝ) :
    (w.map (fun x=>q*f x)).sum=q*(w.map f).sum := by
  induction w with
  | nil=>simp
  | cons a w ih=>simp [ih,mul_add]

private theorem map_sum_mul_right {T : Type*} (w : List T) (q : ℝ) (f : T→ℝ) :
    (w.map (fun x=>f x*q)).sum=(w.map f).sum*q := by
  induction w with
  | nil=>simp
  | cons a w ih=>simp [ih,add_mul]

private theorem map_flatMap_sum {T U : Type*} (l : List T) (f : T→List U) (g : U→ℝ) :
    ((l.flatMap f).map g).sum=(l.map fun t=>((f t).map g).sum).sum := by
  induction l with
  | nil=>simp
  | cons a l ih=>simp [List.flatMap_cons,List.sum_append,ih]

/-- Literal first-killer recursion: choose any actual surviving slot of the
suffix as partner. Exactly one open reserve q is removed, regardless of
where that partner occurs. Multiplying by q gives a polynomial identity,
also valid q=0 and empty suffix. -/
theorem firstContract_budget_exact (P : S→S→ℝ) (q : ℝ) (i : S) (w : List S) :
    q*((firstContractRecords i w).map (uniformRecordBudget P q)).sum =
      q^w.length*(w.map (P i)).sum := by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons j w ih=>
    simp only [firstContractRecords,List.map_cons,List.sum_cons,List.map_map]
    have he : ∀ t : WickRecord S,
        uniformRecordBudget P q ⟨j::t.opens,t.pairs,-t.sign⟩=
          q*uniformRecordBudget P q t := by
      intro t
      simp only [uniformRecordBudget,List.length_cons,pow_succ']
      ring
    change q*(uniformRecordBudget P q ⟨w,[(i,j)],1⟩+
      ((firstContractRecords i w).map fun t=>uniformRecordBudget P q
        ⟨j::t.opens,t.pairs,-t.sign⟩).sum)=q^((j::w).length)*(P i j+(w.map (P i)).sum)
    simp_rw [he]
    rw [map_sum_mul_left,mul_add,ih]
    simp [uniformRecordBudget,pairBudget,pow_succ']
    ring

/-- Adding the first actual occurrence either keeps it open or sends a
contraction to one of the suffix record's actual open occurrences.
No pairing multiplicity or reordered/averaged input appears. -/
theorem extendFirst_budget_exact (P : S→S→ℝ) (q : ℝ) (i : S) (t : WickRecord S) :
    q*((extendFirstRecord i t).map (uniformRecordBudget P q)).sum =
      (q*q+(t.opens.map (P i)).sum)*uniformRecordBudget P q t := by
  have he : ∀z : WickRecord S,
      uniformRecordBudget P q ⟨z.opens,z.pairs++t.pairs,z.sign*t.sign⟩ =
        uniformRecordBudget P q z*pairBudget P t.pairs := by
    intro z
    simp [uniformRecordBudget,pairBudget_append,mul_assoc]
  simp only [extendFirstRecord,List.map_cons,List.sum_cons,List.map_map]
  change q*(uniformRecordBudget P q ⟨i::t.opens,t.pairs,t.sign⟩+
      ((firstContractRecords i t.opens).map fun z=>uniformRecordBudget P q
        ⟨z.opens,z.pairs++t.pairs,z.sign*t.sign⟩).sum)=_
  simp_rw [he]
  rw [map_sum_mul_right,mul_add,←mul_assoc q _ (pairBudget P t.pairs),firstContract_budget_exact]
  simp [uniformRecordBudget,pow_succ']
  ring

/-- A record with distinct signed occurrences has distinct open slots.
Thus summing all actual acceptor choices costs one complete row, not
the maximal occurrence multiplicity. -/
theorem openRow_bound [Fintype S] [DecidableEq S] (P : S→S→ℝ)
    (hP : ∀i j,0≤P i j) (B : ℝ) (hB : ∀i,∑j,P i j≤B)
    (w : List S) (hw : w.Nodup) (i : S) (r : WickRecord S) (hr : r∈actualWickRecords w) :
    (r.opens.map (P i)).sum≤B := by
  have hslots := actualRecordNodup w hw r hr
  have hop : r.opens.Nodup := List.Nodup.of_append_left hslots
  have he : ∀ xs : List S,xs.Nodup→(xs.map (P i)).sum=∑ j∈xs.toFinset,P i j := by
    intro xs hs
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      have hn := List.nodup_cons.mp hs
      simp [List.toFinset_cons,Finset.sum_insert,hn.1,ih hn.2]
  rw [he r.opens hop]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>hP _ _)).trans (hB i)

/-- One exact recursion step, where row B is charged only once and old
record weights are the same positive weights. -/
theorem extendFirst_budget_le [Fintype S] [DecidableEq S] (P : S→S→ℝ)
    (hP : ∀i j,0≤P i j) (q B : ℝ) (hq : 0<q)
    (hB : ∀i,∑j,P i j≤B) (w : List S) (hw : w.Nodup)
    (i : S) (r : WickRecord S) (hr : r∈actualWickRecords w) :
    ((extendFirstRecord i r).map (uniformRecordBudget P q)).sum ≤
      (q+B/q)*uniformRecordBudget P q r := by
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [extendFirst_budget_exact,show q*((q+B/q)*uniformRecordBudget P q r) =
    (q*q+B)*uniformRecordBudget P q r by field_simp]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (openRow_bound P hP B hB w hw i r hr) _)
    (uniformRecordBudget_nonneg P hP q hq.le r)

/-- The exact donor list is exponentially bounded, independently of the
number of distinct signed labels in the finite physical coordinate
space. No estimate of actual complete path weights is inferred. -/
theorem uniformWordBudget_le [Fintype S] [DecidableEq S] (P : S→S→ℝ)
    (hP : ∀i j,0≤P i j) (q B : ℝ) (hq : 0<q) (hB0 : 0≤B)
    (hB : ∀i,∑j,P i j≤B) (w : List S) (hw : w.Nodup) :
    uniformWordBudget P q w≤(q+B/q)^w.length := by
  induction w with
  | nil=>simp [uniformWordBudget,actualWickRecords,uniformRecordBudget,pairBudget]
  | cons i w ih=>
    have hn := List.nodup_cons.mp hw
    unfold uniformWordBudget at *
    rw [actualWickRecords,map_flatMap_sum]
    calc
      _ ≤ ((actualWickRecords w).map fun r=>(q+B/q)*uniformRecordBudget P q r).sum := by
        apply List.sum_le_sum
        intro r hr
        exact extendFirst_budget_le P hP q B hq hB w hn.2 i r hr
      _ = (q+B/q)*((actualWickRecords w).map (uniformRecordBudget P q)).sum :=
        map_sum_mul_left _ _ _
      _ ≤ (q+B/q)*(q+B/q)^w.length :=
        mul_le_mul_of_nonneg_left (ih hn.2) (by positivity)
      _ = _ := by simp [pow_succ']

private theorem listProd_le_constant (A : S→ℝ) (q : ℝ) (hq : 0≤q)
    (hA : ∀i,0≤A i) (hAq : ∀i,A i≤q) (xs : List S) :
    (xs.map A).prod≤q^xs.length := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (hAq a) ih (List.prod_nonneg fun x hx=>by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; exact hA j) hq

/-- Regions(2) actual open + sender + acceptor estimate for the whole
literal finite Wick record list. Inflate B to at least one if needed,
as in the source, and choose q=A0+sqrt B. This yields
(A0+2 sqrt B)^d, including every literal matching exactly as enumerated;
no d! loss. -/
theorem literalWickBudget_le [Fintype S] [DecidableEq S] (P : S→S→ℝ)
    (hP : ∀i j,0≤P i j) (A : S→ℝ) (A0 B : ℝ)
    (hA : ∀i,0≤A i) (hA0 : 0≤A0) (hA' : ∀i,A i≤A0)
    (hB0 : 0<B) (hB : ∀i,∑j,P i j≤B) (w : List S) (hw : w.Nodup) :
    wordBudget P A w≤(A0+2*Real.sqrt B)^w.length := by
  let q := A0+Real.sqrt B
  have hq : 0<q := add_pos_of_nonneg_of_pos hA0 (Real.sqrt_pos.2 hB0)
  have hqA : A0≤q := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hs : B/q≤Real.sqrt B := by
    apply (div_le_iff₀ hq).2
    calc
      B = Real.sqrt B*Real.sqrt B := by rw [←pow_two,Real.sq_sqrt hB0.le]
      _ ≤ Real.sqrt B*q := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA0) (Real.sqrt_nonneg _)
  have hq2 : q+B/q≤A0+2*Real.sqrt B := by dsimp [q]; linarith
  calc
    _ ≤ uniformWordBudget P q w := by
      unfold wordBudget uniformWordBudget
      apply List.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_right (listProd_le_constant A q hq.le hA
        (fun i=>(hA' i).trans hqA) r.opens) (pairBudget_nonneg P hP _)
    _ ≤ (q+B/q)^w.length := uniformWordBudget_le P hP q B hq hB0.le hB w hw
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hq2 _

end Step17Prep.OriginalMarked
