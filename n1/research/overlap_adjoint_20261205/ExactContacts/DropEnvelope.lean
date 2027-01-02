import ExactContacts.ThermalWindow

/-!
# A schedule with a lower increment bound gives an integrable majorant
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {a b d : ℝ} {f : ℝ → ℝ}

def upper (f : ℝ → ℝ) (a b h x : ℝ) :=
  if x ≤ b then l.average (f (max a x)-h) else 0

def gain (f : ℝ → ℝ) (a b h d x : ℝ) :=
  h * (l.upper f a b h x - l.upper f a b h (x+d))

theorem upper_nn (x : ℝ) : 0 ≤ l.upper f a b h x := by
  unfold upper
  split
  · exact l.average_nonneg _
  exact le_rfl

theorem upper_antitone (u : a ≤ b) (k : MonotoneOn f (Set.Icc a b)) (m : h ≤ f a) :
    Antitone (l.upper f a b h) := by
  intro x y e
  by_cases v : y ≤ b
  · have r : max a x ∈ Set.Icc a b := ⟨le_max_left _ _,max_le u (e.trans v)⟩
    have t : max a y ∈ Set.Icc a b := ⟨le_max_left _ _,max_le u v⟩
    have w := k r t (max_le_max le_rfl e)
    have z := m.trans (k ⟨le_rfl,u⟩ r r.1)
    rw [upper,upper,if_pos v,if_pos (e.trans v)]
    exact l.antitone (sub_nonneg.mpr z) (sub_nonneg.mpr (z.trans w)) (sub_le_sub_right w _)
  rw [upper,if_neg v]
  exact l.upper_nn x

theorem gain_major (p : 0 ≤ h) (k : 0 < c) (e : 2*h ≤ c*d)
    (s : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → c*(y-x) ≤ f y - f x)
    (m : h ≤ f a) (w : x ∈ Set.Icc a b) :
    l.change (f x) h ≤ l.gain f a b h d x := by
  have d₀ : 0 ≤ d := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*h).trans e) k
  have u := s a ⟨le_rfl,w.1.trans w.2⟩ x w w.1
  have n : 0 ≤ f x-h := by
    linarith only [u,m,mul_nonneg k.le (sub_nonneg.mpr w.1)]
  rw [change,gain,upper,if_pos w.2,max_eq_right w.1]
  apply mul_le_mul_of_nonneg_left (sub_le_sub_left _ _) p
  by_cases v : x+d ≤ b
  · have j := le_add_of_nonneg_right d₀ (a:=x)
    have q := s x w (x+d) ⟨w.1.trans j,v⟩ j
    rw [upper,if_pos v,max_eq_right (w.1.trans j)]
    rw [add_sub_cancel_left] at q
    apply l.antitone
    · exact show 0 ≤ f x+h by linarith
    · exact show 0 ≤ f (x+d)-h by linarith
    linarith
  rw [upper,if_neg v]
  exact l.average_nonneg _

end TiltLaw

end ExactContacts.Curvature
