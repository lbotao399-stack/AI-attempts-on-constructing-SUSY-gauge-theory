import SectorGap.JetMap

/-!
# Representatives of every classical label at its original dimension

The input may contain cancellations between non-invariant words.
The same map is used on all the words before testing invariance.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

def slice (m : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, wordWeight l = m ∧ Wick.Grouped l ∧ P = word l}

theorem grade_slice (m : ℕ) : grade m ≤ slice m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,e,s,rfl⟩
  exact Submodule.subset_span ⟨l,e,grouped s,rfl⟩

theorem slice_grouped (m : ℕ) : slice m ≤ Wick.groupedSpace := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,_,s,rfl⟩
  exact Submodule.subset_span ⟨l,s,rfl⟩

theorem slice_raw {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : slice m ≤ rawDim n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,e,_,rfl⟩
  refine Submodule.subset_span ⟨l,?_,e.le.trans h,rfl⟩
  rintro rfl
  exact hm.ne e

theorem slice_coeff {m : ℕ} {P : Raw} (h : P ∈ slice m)
    {l : List Factor} (e : wordWeight l ≠ m) : coeffL l P = 0 := by
  unfold slice at h
  induction h using Submodule.span_induction with
  | mem Q k =>
    obtain ⟨u,d,_,rfl⟩ := k
    exact (coeff_word l u).trans (if_neg fun z : u = l => e (z ▸ d))
  | zero => rw [map_zero]
  | add A B _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | smul c A _ ha => rw [map_smul,ha,smul_zero]

theorem positive {l : List Factor} (d : l ≠ []) : 0 < wordWeight l := by
  obtain ⟨p,u,rfl⟩ := List.exists_cons_of_ne_nil d
  exact lt_of_lt_of_le (by decide : 0 < 3)
    ((minimum p).trans (Wick.letter_bound List.mem_cons_self))

structure Reduction where
  op : Raw →ₗ[ℂ] Raw
  exactWeight : ∀ l, op (word l) ∈ slice (wordWeight l)
  gauge : ∀ u P, op (turn u P) = turn u (op P)
  same : ∀ P, classicalZero.mkQ (op P) = classicalZero.mkQ P

def ordered : Reduction :=
  ⟨normalize.toLinearMap,fun l => grade_slice _ (normalize_word l),normalize_turn,normalize_class⟩

variable (A : Reduction)

theorem Reduction.raw {k : ℕ} {P : Raw} (h : P ∈ rawDim k) :
    A.op P ∈ rawDim k ⊓ Wick.groupedSpace := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q u =>
    obtain ⟨l,d,b,rfl⟩ := u
    exact ⟨slice_raw (positive d) b (A.exactWeight l),slice_grouped _ (A.exactWeight l)⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ x y => rw [map_add]; exact add_mem x y
  | smul c P _ x => rw [map_smul]; exact Submodule.smul_mem _ _ x

theorem Reduction.polynomial {k : ℕ} {P : Raw} (h : P ∈ polyDim k) :
    A.op P ∈ polyDim k ⊓ Wick.groupedSpace :=
  ⟨⟨(A.raw h.1).1,fun u => (A.gauge u P).symm.trans (congrArg _ (h.2 u))⟩,(A.raw h.1).2⟩

theorem labels_grouped (k : ℕ) (V : Label) (h : V ∈ Label.dim k) :
    ∃ Q ∈ polyDim k, Q ∈ Wick.groupedSpace ∧ classicalZero.mkQ Q = V.1 := by
  obtain ⟨P,d,e⟩ := (show V.1 ∈ labelsUpTo k from h)
  exact ⟨_,(ordered.polynomial d).1,(ordered.polynomial d).2,(ordered.same P).trans e⟩

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.slice_coeff
#print axioms SectorGap.LocalOrder.Jets.Reduction.raw
#print axioms SectorGap.LocalOrder.Jets.Reduction.polynomial
#print axioms SectorGap.LocalOrder.Jets.labels_grouped
