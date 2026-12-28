import WordSeries

/-!
# Paying two complete root sums and the common interaction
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

variable {p q e f j r b x V : ℝ}

theorem marked_monotone
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hj : 0 ≤ j) (hr : 0 ≤ r)
    (P : p ≤ b*V) (Q : q ≤ b*V) (E : e ≤ x*V) (F : f ≤ x*V)
    (J : j ≤ x*V^2) (R : r ≤ 2*x) :
    markedCost p q e f j r ≤ markedCost (b*V) (b*V) (x*V) (x*V) (x*V^2) (2*x) := by
  have u := hp.trans P
  have v := he.trans E
  have t := hj.trans J
  have l := hr.trans R
  unfold markedCost
  gcongr

theorem scale_marked (b x V : ℝ) :
    markedCost (b*V) (b*V) (x*V) (x*V) (x*V^2) (2*x) =
      x*((b+x) + b + 1 + 2*((b+x)^2+x))*V^2 := by
  unfold markedCost
  ring

theorem marked_coefficient (B : 1 ≤ b) (X : 0 ≤ x) (h : x ≤ 1/2) :
    (b+x) + b + 1 + 2*((b+x)^2+x) ≤ 14*b^2 := by
  have p : (b+x)^2 ≤ (2*b)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  nlinarith only [B,X,h,p,sq_nonneg (b-1)]

structure Increments (n : ℕ) where
  first : WordSum n
  second : WordSum n
  extraFirst : WordSum n
  extraSecond : WordSum n
  joint : WordSum n
  interaction : WordSum n

def Increments.control (z : Increments n) (r b x : ℝ) : Prop :=
  wordCost r z.first ≤ b*(n:ℝ)^4 ∧ wordCost r z.second ≤ b*(n:ℝ)^4 ∧
  wordCost r z.extraFirst ≤ x*(n:ℝ)^4 ∧ wordCost r z.extraSecond ≤ x*(n:ℝ)^4 ∧
  wordCost r z.joint ≤ x*((n:ℝ)^4)^2 ∧ wordCost r z.interaction ≤ x

def Increments.source (z : Increments n) (k : ℕ) :=
  markedWords (z.first++z.extraFirst) (z.second++z.extraSecond)
    z.joint (extraSeries z.interaction k)

def Increments.rest (z : Increments n) (k : ℕ) :=
  spentWords z.first z.second z.extraFirst z.extraSecond z.joint (extraSeries z.interaction k)

theorem volume_bound {z : Increments n} (p : 0 ≤ r)
    (B : 1 ≤ b) (X : 0 ≤ x) (h : x ≤ 1/2) (a : z.control r b x) (k : ℕ) :
    wordCost r (z.rest k) ≤ (x*(14*b^2))*(n:ℝ)^8 := by
  obtain ⟨P,Q,E,F,J,R⟩ := a
  rw [Increments.rest,spent_cost]
  refine (marked_monotone (wordCost_pos p _) (wordCost_pos p _) (wordCost_pos p _)
    (wordCost_pos p _) (wordCost_pos p _) (wordCost_pos p _) P Q E F J
    ((extra_cost p _ (R.trans h) k).trans (by gcongr))).trans ?_
  rw [scale_marked,←pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (marked_coefficient B X h) X) (by positivity)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.marked_monotone
#print axioms XuGap.MagneticGrid.scale_marked
#print axioms XuGap.MagneticGrid.marked_coefficient
#print axioms XuGap.MagneticGrid.volume_bound
