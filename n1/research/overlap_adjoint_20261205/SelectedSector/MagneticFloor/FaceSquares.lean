import Mathlib

/-! Gram plane §3. Finite real Gram kernels on a compact space
and their uniform limits. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def faceSquares (X : Type) [TopologicalSpace X] : Set C(X × X, ℝ) :=
  {k | ∃ (ι : Type) (_ : Fintype ι) (v : ι → C(X, ℝ)),
    ∀ x y, k (x,y) = ∑ i, v i x * v i y}

variable {f g : C(X × X, ℝ)}

omit [CompactSpace X] in
theorem face_square (v : C(X, ℝ)) :
    (⟨fun p => v p.1 * v p.2, by fun_prop⟩ : C(X × X, ℝ)) ∈ faceSquares X := by
  refine ⟨Unit,inferInstance,fun _ => v,fun x y => ?_⟩
  simp

omit [CompactSpace X] in
theorem face_squares_add (hf : f ∈ faceSquares X) (hg : g ∈ faceSquares X) :
    f+g ∈ faceSquares X := by
  obtain ⟨ι,i,v,hv⟩ := hf
  obtain ⟨κ,j,w,hw⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim v w,fun x y => ?_⟩
  simp only [ContinuousMap.add_apply,hv,hw,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

omit [CompactSpace X] in
theorem face_squares_mul (hf : f ∈ faceSquares X) (hg : g ∈ faceSquares X) :
    f*g ∈ faceSquares X := by
  obtain ⟨ι,i,v,hv⟩ := hf
  obtain ⟨κ,j,w,hw⟩ := hg
  refine ⟨ι × κ,inferInstance,fun q => v q.1 * w q.2,fun x y => ?_⟩
  simp only [ContinuousMap.mul_apply,hv,hw,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem face_add (hf : f ∈ closure (faceSquares X)) (hg : g ∈ closure (faceSquares X)) :
    f+g ∈ closure (faceSquares X) :=
  map_mem_closure₂ (f := (·+·)) continuous_add hf hg (fun _ h _ k => face_squares_add h k)

theorem face_mul (hf : f ∈ closure (faceSquares X)) (hg : g ∈ closure (faceSquares X)) :
    f*g ∈ closure (faceSquares X) :=
  map_mem_closure₂ (f := (·*·)) continuous_mul hf hg (fun _ h _ k => face_squares_mul h k)

omit [CompactSpace X] in
theorem face_const {a : ℝ} (ha : 0 ≤ a) : ContinuousMap.const (X × X) a ∈ closure (faceSquares X) := by
  apply subset_closure
  refine ⟨Unit,inferInstance,fun _ => ContinuousMap.const X (Real.sqrt a),fun x y => ?_⟩
  simp [Real.mul_self_sqrt ha]

theorem face_smul {a : ℝ} (ha : 0 ≤ a) (hf : f ∈ closure (faceSquares X)) :
    a • f ∈ closure (faceSquares X) :=
  face_mul (face_const ha) hf

theorem face_convex (X : Type) [TopologicalSpace X] [CompactSpace X] :
    Convex ℝ (closure (faceSquares X)) := by
  intro f hf g hg a b ha hb _
  exact face_add (face_smul ha hf) (face_smul hb hg)

#print axioms XuGap.SelectedSector.faceSquares
#print axioms XuGap.SelectedSector.face_square
#print axioms XuGap.SelectedSector.face_squares_add
#print axioms XuGap.SelectedSector.face_squares_mul
#print axioms XuGap.SelectedSector.face_add
#print axioms XuGap.SelectedSector.face_mul
#print axioms XuGap.SelectedSector.face_const
#print axioms XuGap.SelectedSector.face_smul
#print axioms XuGap.SelectedSector.face_convex
end XuGap.SelectedSector
