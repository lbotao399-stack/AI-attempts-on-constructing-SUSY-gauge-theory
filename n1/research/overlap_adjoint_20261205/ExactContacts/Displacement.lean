import ExactContacts.ResponseTest

/-!
# Absolute stability of the physical derivative on the square of the disk scale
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

variable {ε : ℝ}

variable {r : ℝ} (F : CouplingFamily)

theorem width_admitted (a : x ∈ F.I) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ u : ℝ, u ≤ 1/2 → 0 ≤ (F.tr x).β i N - width F i N u := by
  obtain ⟨d,h,_,y⟩ := F.rate
  filter_upwards [(running (F.tr F.lo) i).eventually_ge_atTop 2] with N z
  intro u k
  have e := (y i N _ ⟨le_rfl,F.lt.le⟩ x a a.1).1
  have p : 0 ≤ d*(x-F.lo) := mul_nonneg h.le (sub_nonneg.mpr a.1)
  unfold width
  linarith only [z,p,e,radius_small ((F.tr F.lo).size i N) z k]

theorem region_shrink (g : region n β h ε) (u : r ≤ h) {d : ℝ} (p : ε ≤ d) :
    region n β r d := by
  intro t a s
  obtain ⟨b,e⟩ := g t a (s.trans u)
  exact ⟨b.trans p,e.trans p⟩

def inner (i N : ℕ) (u : ℝ) := min (width F i N u/2) ((width F i N u)^2)

theorem control {s : ℕ → ℕ} (a : Tendsto s atTop atTop) {u : ℕ → ℝ}
    (w : ∀ᶠ j in atTop, 0 ≤ u j ∧ u j ≤ 1/2) (v : Summable fun j => (u j)^2) :
    ∀ᵐ x ∂volume.restrict F.I, ∀ (i : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ j in atTop, region ((F.tr x).size i (s j)) ((F.tr x).β i (s j))
        (inner F i (s j) (u j)) ε := by
  filter_upwards [selected_windows F a w v,ae_restrict_mem measurableSet_Icc] with x t b
  intro i ε h
  let d := min (1/2) (Real.sqrt (ε/34))
  have p : 0 < d := by unfold d; positivity
  have y : d ≤ 1/2 := min_le_left _ _
  have z : 34*d^2 ≤ ε := by
    have j := pow_le_pow_left₀ p.le (show d ≤ Real.sqrt (ε/34) from min_le_right _ _) 2
    rw [Real.sq_sqrt (by positivity)] at j
    linarith only [j]
  filter_upwards [t i false d p y,t i true d p y,w,a.eventually (width_admitted F b i)]
    with j g q e m
  have k : ∀ P, Physical ((F.tr x).lattice i (s j)) P ((F.tr x).β i (s j))
      (width F i (s j) (u j)) d := by
    rintro (_|_)
    · exact g
    exact q
  have l := region_of ((F.tr x).lattice i (s j)) k (m _ e.2)
    (inner F i (s j) (u j)) (min_le_left _ _) (min_le_right _ _)
  exact region_shrink l le_rfl z

end TiltLaw

end ExactContacts.Curvature
