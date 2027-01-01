import ChargeLimit.Bulk.Independent

/-! Select distinct faces in the article ordering. Reversing orientation leaves the radial Gaussian unchanged. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def face (e : Edge (N*2)) : Force.Face N :=
  (e.1,min e.2 (dir e.1),max e.2 (dir e.1))

lemma face_inj (N : ℕ+) : Function.Injective (face (N:=N)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simp only [face,Prod.mk.injEq] at h
  obtain ⟨rfl,h₁,h₂⟩ := h
  simp only [min_def,max_def] at h₁ h₂
  have hij : i = j := by split_ifs at h₁ h₂ <;> omega
  rw [hij]

lemma face_sub (N : ℕ+) : (pivots (N*2)).image face ⊆ faces N := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hh := (pivot.mp he).2
  change min e.2 (dir e.1) < max e.2 (dir e.1)
  rcases lt_or_gt_of_ne hh with h|h
  · rwa [min_eq_left h.le,max_eq_right h.le]
  rwa [min_eq_right h.le,max_eq_left h.le]

lemma orientation (U : GaugeField (N*2)) (e : Edge (N*2)) :
    chord (Force.loop (face e) U) = chord (square e U) := by
  rcases le_total e.2 (dir e.1) with h|h
  · rw [Force.loop,face,min_eq_left h,max_eq_right h]
    rfl
  rw [Force.loop,face,min_eq_right h,max_eq_left h]
  change chord (Forest.loop U e.1 (dir e.1) e.2) = _
  rw [Forest.loop_swap,Forest.su.inv]
  rfl

end ChargeLimit.Bulk
