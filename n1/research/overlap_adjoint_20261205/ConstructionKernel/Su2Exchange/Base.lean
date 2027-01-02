import Su2Exchange.Coercive
import Su2Exchange.FixedLinks

/-! The canonical fine lift has curvature exactly on the double crossings and retains arbitrary coarse links. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

omit [NeZero n] in
theorem base_tree (V : Config n) {e : Free n} (h : e ∈ forest n) : baseLink V e.val = 1 := by
  obtain ⟨x,u,μ,i,hi,rfl⟩ := (mem_filter.mp h).2
  simp only [baseLink,twig,stem,Equiv.symm_apply_apply,(cursor_segment u μ).1,if_neg hi]

omit [NeZero n] in
theorem base_field (V : Config n) : slice V (baseFree V) = baseLink V := by
  funext e
  obtain ⟨a,rfl⟩ := (linkOrder n).surjective e
  rcases a with e|⟨x,μ⟩
  · rw [free_order]
    by_cases h : e ∈ forest n
    · rw [base_tree V h,slice,rebuild_free,attach_unit _ h]
    exact slice_entry V _ ⟨e,h⟩
  rw [solved_order,slice_solved]
  simp only [baseLink,solved,piece,Equiv.symm_apply_apply,axis_self,if_true]

omit [NeZero n] in
theorem same_link (V : Config n) (y z : Remaining n → SU2) (e : Link (n*3))
    (h : ∀ l : Remaining n, l.val.val = e → y l = z l) :
    slice V y e = slice V z e := by
  obtain ⟨a,rfl⟩ := (linkOrder n).surjective e
  rcases a with e|e
  · rw [free_order]
    by_cases he : e ∈ forest n
    · rw [slice,slice,rebuild_free,rebuild_free,attach_unit _ he,attach_unit _ he]
    exact (slice_entry V y ⟨e,he⟩).trans ((h ⟨e,he⟩ rfl).trans (slice_entry V z ⟨e,he⟩).symm)
  rw [solved_order,slice_solved,slice_solved]

omit [NeZero n] in
theorem compare_link (V : Config n) (y z : Remaining n → SU2) (e : Link (n*3))
    (he : 0 ≤ ε) (h : ∀ l : Remaining n, l.val.val = e →
      ‖fundamental (y l) - fundamental (z l)‖ ≤ ε) :
    ‖fundamental (slice V y e) - fundamental (slice V z e)‖ ≤ ε := by
  by_cases ht : ∃ l : Remaining n, l.val.val = e
  · obtain ⟨l,rfl⟩ := ht
    rw [slice_entry,slice_entry]
    exact h l rfl
  rw [same_link V y z _ (fun l hl => (ht ⟨l,hl⟩).elim),sub_self,norm_zero]
  exact he

theorem base_face (V : Config n) (x : Site n) (u : Site 3) (hne : μ ≠ ν) :
    plaquette (baseLink V) (cells n (x,u)) μ ν =
    if coord u μ = 2 ∧ coord u ν = 2 then plaquette V x μ ν else 1 := by
  simp only [plaquette,next_cell,baseLink,Equiv.symm_apply_apply,coord_step,
    if_neg hne,if_neg hne.symm,cellSite]
  by_cases h : coord u μ = 2 <;> by_cases k : coord u ν = 2 <;>
    simp only [h,k,if_true,if_false,true_and,false_and,fund_one,star_one,Matrix.one_mul,
      Matrix.mul_one,fund_unitaryR]

theorem base_size (V : Config n) (x : Site n) (u : Site 3) (hne : μ ≠ ν) :
    faceSize (baseLink V) (cells n (x,u)) μ ν ≤ faceSize V x μ ν := by
  unfold faceSize
  rw [base_face V x u hne]
  split_ifs
  · exact le_rfl
  rw [sub_self,norm_zero]
  exact norm_nonneg _

end XuGap.Su2Construction.Exchange
end
