import SeriesLimit

/-!
# Cutoff independent cost of all extra terms and both complete site sums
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

open Filter Topology
variable {u v w t : Fields n} {e b : ℝ} {z : Increments n}
variable {l : List (Fields n)} {f g : Site n → ℝ} {L : List Stencil}

def leadingBudget (d : Band U B) (D : ℝ) (s : Selection) (L : List Stencil) :=
  1 + 144*wordRadius d D s^2*stencilMass L

theorem leading_one (d : Band U B) (D : ℝ) (s : Selection) (L : List Stencil) :
    1 ≤ leadingBudget d D s L := by
  have a := stencilMass_nonneg L
  exact le_add_of_nonneg_right (by positivity)

structure NormalTerms (d : Band U B) (D : ℝ) (s : Selection) (L : List Stencil)
    (f g : Site n → ℝ) (z : Increments n) (e : ℝ) : Prop where
  first : z.first = asWords (stencilList L U f)
  second : z.second = asWords (stencilList L U g)
  price₁ : wordCost (wordRadius d D s) z.extraFirst ≤ e*(n:ℝ)^4
  price₂ : wordCost (wordRadius d D s) z.extraSecond ≤ e*(n:ℝ)^4
  jointly : wordCost (wordRadius d D s) z.joint ≤ e*((n:ℝ)^4)^2
  unmarked : wordCost (wordRadius d D s) z.interaction ≤ e

theorem leading_control (d : Band U B) (D : ℝ) (s : Selection) (L : List Stencil)
    (pf : unitTest f) :
    wordCost (wordRadius d D s) (asWords (stencilList L U f)) ≤
      leadingBudget d D s L * (n:ℝ)^4 :=
  (stencil_word_cost L U pf _).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem normal_control (pf : unitTest f) (pg : unitTest g) (a : NormalTerms d D s L f g z e) :
    z.control (wordRadius d D s) (leadingBudget d D s L) e := by
  refine ⟨?_,?_,a.price₁,a.price₂,a.jointly,a.unmarked⟩
  · rw [a.first]
    exact leading_control d D s L pf
  · rw [a.second]
    exact leading_control d D s L pg

def remainderBudget (d : Band U B) (D : ℝ) (s : Selection) (L : List Stencil) :=
  zeroCost D B d.A^4 * (14*leadingBudget d D s L^2)

theorem remainder_control (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (a : allowed d l) (four : l.length = 4)
    (pf : unitTest f) (pg : unitTest g) (c : NormalTerms d D s L f g z e)
    (small : e ≤ 1/2) (k : ℕ) :
    ‖wordRead Z l (z.rest k)‖ ≤ Z.D.det.re * (remainderBudget d D s L * e) := by
  have r := wordRadius_nonneg p d s
  have w := volume_bound r (leading_one _ _ _ _) ((wordCost_pos r _).trans c.unmarked)
    small (normal_control pf pg c) k
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine (wordRead_estimate p h g₀ q o l a four _).trans
    (mul_le_mul_of_nonneg_left ?_ (determinant_nonnegative o))
  refine (mul_le_mul_of_nonneg_left w (by positivity :
    0 ≤ zeroCost D B d.A^4*(n:ℝ)⁻¹^8)).trans_eq ?_
  unfold remainderBudget
  field_simp
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.leading_one
#print axioms XuGap.MagneticGrid.leading_control
#print axioms XuGap.MagneticGrid.normal_control
#print axioms XuGap.MagneticGrid.remainder_control
