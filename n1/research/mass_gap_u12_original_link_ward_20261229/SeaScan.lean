import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Measurable scans of a finite set of distinct real levels

The hypothesis tests only whether the level set meets each fixed
closed interval. Repeated eigenvectors and nonmeasurable choices of
diagonalizing bases never enter the scan.
-/

noncomputable section
open MeasureTheory Finset
namespace XuGap.Measured.Sea

variable {Ω : Type} [MeasurableSpace Ω] {s : Ω → Finset ℝ}

structure Scan (s : Ω → Finset ℝ) : Prop where
  range : ∀ z, ∀ x ∈ s z, 0 ≤ x ∧ x ≤ 1
  hit : ∀ a b : ℝ, MeasurableSet {z | ∃ x ∈ s z, a ≤ x ∧ x ≤ b}

def lastPoint (t : Finset ℝ) := (insert (-1) t).max' (insert_nonempty _ _)

def omitLast (t : Finset ℝ) := t.erase (lastPoint t)

theorem last_ge (t : Finset ℝ) {x : ℝ} (hx : x ∈ t) : x ≤ lastPoint t :=
  le_max' _ _ (mem_insert_of_mem hx)

theorem last_spec (t : Finset ℝ) : lastPoint t = -1 ∨ lastPoint t ∈ t :=
  mem_insert.mp (max'_mem _ _)

theorem last_or_empty (t : Finset ℝ) (h : ∀ x ∈ t, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ lastPoint t ↔ lastPoint t ∈ t := by
  constructor
  · intro ht
    exact (last_spec t).resolve_left (ne_of_gt (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) ht))
  · exact fun h' => (h _ h').1

theorem last_meas (h : Scan s) : Measurable (fun z => lastPoint (s z)) := by
  apply measurable_of_Ici
  intro a
  change MeasurableSet {z | a ≤ lastPoint (s z)}
  by_cases ha : a ≤ -1
  · have e : {z | a ≤ lastPoint (s z)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      exact ha.trans (le_max' _ _ (mem_insert_self _ _))
    rw [e]
    exact MeasurableSet.univ
  · have e : {z | a ≤ lastPoint (s z)} = {z | ∃ x ∈ s z, a ≤ x ∧ x ≤ 1} := by
      ext z
      constructor
      · intro hz
        have hx := (last_spec (s z)).resolve_left (fun e => ha ((show a ≤ lastPoint (s z) from hz).trans_eq e))
        exact ⟨_,hx,hz,(h.range z _ hx).2⟩
      · rintro ⟨x,hx,hax,_⟩
        exact hax.trans (last_ge _ hx)
    rw [e]
    exact h.hit _ _

theorem scan_omit (h : Scan s) : Scan (fun z => omitLast (s z)) where
  range z x hx := h.range z x (mem_of_mem_erase hx)
  hit a b := by
    have e : {z | ∃ x ∈ omitLast (s z), a ≤ x ∧ x ≤ b} =
        ⋃ q : ℚ, {z | ∃ x ∈ s z, a ≤ x ∧ x ≤ min b (q:ℝ)} ∩
          {z | (q:ℝ) < lastPoint (s z)} := by
      ext z
      constructor
      · rintro ⟨x,hx,hl,hr⟩
        have hh := mem_erase.mp hx
        obtain ⟨q,hq,h'⟩ := exists_rat_btwn (lt_of_le_of_ne (last_ge _ hh.2) hh.1)
        exact Set.mem_iUnion.mpr ⟨q,⟨x,hh.2,hl,le_min hr hq.le⟩,h'⟩
      · intro hz
        obtain ⟨q,⟨x,hx,hl,hr⟩,h'⟩ := Set.mem_iUnion.mp hz
        have hq := le_min_iff.mp hr
        exact ⟨x,mem_erase.mpr ⟨ne_of_lt (hq.2.trans_lt h'),hx⟩,hl,hq.1⟩
    rw [e]
    exact MeasurableSet.iUnion fun q => (h.hit _ _).inter (measurableSet_lt measurable_const (last_meas h))

#print axioms XuGap.Measured.Sea.Scan
#print axioms XuGap.Measured.Sea.lastPoint
#print axioms XuGap.Measured.Sea.omitLast
#print axioms XuGap.Measured.Sea.last_ge
#print axioms XuGap.Measured.Sea.last_spec
#print axioms XuGap.Measured.Sea.last_or_empty
#print axioms XuGap.Measured.Sea.last_meas
#print axioms XuGap.Measured.Sea.scan_omit

end XuGap.Measured.Sea
