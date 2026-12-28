import WordSums

/-!
# The signed functional on a finite ordered sum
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
open Matrix
variable {m : ℕ} {Z : Reading d m}

def wordRead (Z : Reading d m) (l : List (Fields n)) (P : WordSum n) :=
  (P.map (fun z => z.1 * markedEntry Z l z.2)).sum

theorem wordRead_add (Z : Reading d m) (l : List (Fields n)) (P Q : WordSum n) :
    wordRead Z l (P++Q) = wordRead Z l P + wordRead Z l Q := by
  simp [wordRead]

def wordRadius (d : Band U B) (D : ℝ) (s : Selection) := wholeLetter d D s + 4

theorem wordRadius_nonneg (p : 0 ≤ D) (d : Band U B) (s : Selection) :
    0 ≤ wordRadius d D s := by
  exact add_nonneg (zero_le_one.trans (letterCost_one d.ha (complementCost_pos p s).le))
    (by norm_num)

theorem determinant_nonnegative (o : Ordered Z) : 0 ≤ Z.D.det.re := by
  rw [reading_sign Z o,Complex.ofReal_re]
  exact norm_nonneg _

theorem wordRead_estimate (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (l : List (Fields n)) (a : allowed d l) (four : l.length = 4)
    (P : WordSum n) :
    ‖wordRead Z l P‖ ≤ Z.D.det.re *
      (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*wordCost (wordRadius d D s) P) := by
  induction P with
  | nil => simp [wordRead,wordCost]
  | cons z P ih =>
    change ‖z.1 * markedEntry Z l z.2 + wordRead Z l P‖ ≤
      _ * (_ * (wordWeight (wordRadius d D s) z + wordCost (wordRadius d D s) P))
    rw [mul_add,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (marked_bound p h g q o l a four z.2) (norm_nonneg _)).trans_eq ?_
    unfold wordWeight wordRadius
    ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.wordRead_add
#print axioms XuGap.MagneticGrid.wordRadius_nonneg
#print axioms XuGap.MagneticGrid.determinant_nonnegative
#print axioms XuGap.MagneticGrid.wordRead_estimate
