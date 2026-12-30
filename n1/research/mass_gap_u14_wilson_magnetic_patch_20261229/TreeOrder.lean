import WilsonPatch.TreeSite

/-!
# Exactly three pivots at every non-root endpoint
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

def activeAxes (z : Site n) := univ.filter fun i : Fin 4 => coord z i ≠ 0

theorem has_axis {z : Site n} (h : z ≠ 0) : (activeAxes z).Nonempty := by
  by_contra a
  apply h
  apply site_zero
  intro i
  by_contra b
  exact a ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩⟩

def lead (z : Site n) : Fin 4 := if h : z ≠ 0 then (activeAxes z).min' (has_axis h) else 0

theorem lead_nz {z : Site n} (h : z ≠ 0) : coord z (lead z) ≠ 0 := by
  rw [lead,dif_pos h]
  exact (mem_filter.mp (min'_mem (activeAxes z) (has_axis h))).2

theorem lead_le {z : Site n} {i : Fin 4} (h : coord z i ≠ 0) : lead z ≤ i := by
  have p : z ≠ 0 := fun e => h (e.symm ▸ zero_coord i)
  rw [lead,dif_pos p]
  exact min'_le (activeAxes z) i (mem_filter.mpr ⟨mem_univ i,h⟩)

def selected (l : Link n) := endpoint l ≠ 0 ∧ lead (endpoint l) ≠ l.2

open scoped Classical in
def pivots (n : ℕ) [NeZero n] : Finset (Link n) := univ.filter selected

theorem mem_pivots (l : Link n) : l ∈ pivots n ↔ selected l := by simp [pivots]

theorem chosen_in (z : Site n) (i : Fin 4) :
    incoming z i ∈ pivots n ↔ z ≠ 0 ∧ lead z ≠ i := by
  rw [mem_pivots,selected,head_in];rfl

theorem pivot_count (n : ℕ) [NeZero n] : (pivots n).card = 3*n^4 - 3 := by
  classical
  let f (z : Site n) := univ.erase (lead z)
  let s := (univ.erase (0:Site n)).sigma f
  let g (p : (Σ _ : Site n, Fin 4)) := incoming p.1 p.2
  have h : s.image g = pivots n := by
    ext l
    constructor
    · intro a
      obtain ⟨⟨z,i⟩,p,rfl⟩ := mem_image.mp a
      obtain ⟨x,y⟩ := mem_sigma.mp p
      exact (chosen_in z i).mpr ⟨(mem_erase.mp x).1,(mem_erase.mp y).1.symm⟩
    · intro a
      obtain ⟨x,y⟩ := (mem_pivots l).mp a
      exact mem_image.mpr ⟨⟨endpoint l,l.2⟩,mem_sigma.mpr
        ⟨mem_erase.mpr ⟨x,mem_univ _⟩,mem_erase.mpr ⟨y.symm,mem_univ _⟩⟩,in_head _⟩
  have a : Function.Injective g := by
    rintro ⟨z,i⟩ ⟨y,j⟩ e
    change incoming z i = incoming y j at e
    have u := congrArg endpoint e
    rw [head_in,head_in] at u
    have v : i = j := congrArg Prod.snd e
    subst y j
    rfl
  rw [←h,card_image_of_injective s a]
  have b (z) : (f z).card = 3 := by simp [f,card_erase_of_mem]
  have c : Fintype.card (Site n) = n^4 := by simp [Site];ring
  simp only [s,card_sigma,b,sum_const,card_erase_of_mem (mem_univ _),card_univ,c,smul_eq_mul]
  omega

#print axioms XuGap.MagneticGrid.WilsonPatch.activeAxes
#print axioms XuGap.MagneticGrid.WilsonPatch.has_axis
#print axioms XuGap.MagneticGrid.WilsonPatch.lead
#print axioms XuGap.MagneticGrid.WilsonPatch.lead_nz
#print axioms XuGap.MagneticGrid.WilsonPatch.lead_le
#print axioms XuGap.MagneticGrid.WilsonPatch.selected
#print axioms XuGap.MagneticGrid.WilsonPatch.pivots
#print axioms XuGap.MagneticGrid.WilsonPatch.mem_pivots
#print axioms XuGap.MagneticGrid.WilsonPatch.chosen_in
#print axioms XuGap.MagneticGrid.WilsonPatch.pivot_count

end XuGap.MagneticGrid.WilsonPatch
