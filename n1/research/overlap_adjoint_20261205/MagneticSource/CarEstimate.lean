import CarStrip

/-!
# Uniform four-column bound for every ordered excitation word
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}

def wordSize (w : List (Source n)) := (w.map (fun z => slotSum z.2)).prod

omit [NeZero n] in
theorem wordSize_nonneg (w : List (Source n)) : 0 ≤ wordSize w := by
  induction w with
  | nil => exact zero_le_one
  | cons z w ih => exact mul_nonneg (slotSum_nonneg z.2) ih

theorem strip_seed (d : Band U B) (r : List (Fields n)) (a : ‖filled r‖ = 1)
    (p : ∀ v ∈ r, v ∈ (missing d.F)ᗮ) {e : ℝ} (q : 0 ≤ e) (j : ℕ) :
    stripBound d j e 1 (filled r) := by
  intro l _ b
  cases l with
  | nil => simpa only [strip,List.length_nil,pow_zero,one_mul,LinearMap.id_apply] using a.le
  | cons u l =>
    have h := filled_erase r u (fun v hv =>
      ((missing d.F).mem_orthogonal v).mp (p v hv) u (b u List.mem_cons_self).1)
    rw [strip_cons,h,map_zero,norm_zero]
    positivity

theorem strip_all (T : BandSlope d) (r : List (Fields n)) (a : ‖filled r‖ = 1)
    (p : ∀ v ∈ r, v ∈ (missing d.F)ᗮ) {e C : ℝ} (q : costs T e C)
    (j : ℕ) (w : List (Source n)) :
    stripBound d j e ((C+j)^w.length * wordSize w) (letters (finalLetter T) w (filled r)) := by
  have c := q.2.1
  induction w with
  | nil =>
    simpa only [letters,LinearMap.id_apply,wordSize,List.map_nil,List.prod_nil,
      List.length_nil,pow_zero,one_mul] using strip_seed d r a p q.1 j
  | cons z w ih =>
    have b := wordSize_nonneg w
    have t := strip_letter q z ih (by positivity)
    rw [letter_action,List.length_cons,pow_succ,
      show wordSize (z::w) = slotSum z.2*wordSize w from rfl]
    convert t using 1
    ring

theorem stripped_amplitude (T : BandSlope d) (r : List (Fields n)) (a : ‖filled r‖ = 1)
    (p : ∀ v ∈ r, v ∈ (missing d.F)ᗮ) {e C : ℝ} (q : costs T e C)
    (l : List (Fields n)) (b : allowed d l) (w : List (Source n)) :
    ‖⟪filled (l++r),letters (finalLetter T) w (filled r)⟫_ℂ‖ ≤
      e^l.length * ((C+l.length)^w.length * wordSize w) := by
  rw [strip_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [a,one_mul]
  exact strip_all T r a p q _ w l le_rfl b

theorem conjugated_four (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (T : BandSlope d) (r : List (Fields n)) (a : ‖filled r‖ = 1)
    (o : ∀ v ∈ r, v ∈ (missing d.F)ᗮ)
    (l : List (Fields n)) (b : allowed d l) (four : l.length = 4) (w : List (Source n)) :
    ‖⟪filled (l++r),letters (finalLetter T) w (filled r)⟫_ℂ‖ ≤
      zeroCost D B d.A^4 * (n:ℝ)⁻¹^8 * (wholeLetter d D s+4)^w.length * wordSize w := by
  refine (stripped_amplitude T r a o (actual_costs p h g d q T) l b w).trans_eq ?_
  rw [four,smallLetter]
  push_cast
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.wordSize_nonneg
#print axioms XuGap.MagneticGrid.strip_seed
#print axioms XuGap.MagneticGrid.strip_all
#print axioms XuGap.MagneticGrid.stripped_amplitude
#print axioms XuGap.MagneticGrid.conjugated_four
