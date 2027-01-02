import ExactContacts.MagneticLaw

/-!
# A single almost-everywhere estimate for the saturated numerator and the magnetic denominator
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

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

variable {s : ℕ → ℕ} {u : ℕ → ℝ} {R : ℝ}

def FixedPair (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test)
    (v : Marked.Profiles X.d f g) (y h ε : ℝ) : Prop :=
  0 < Marked.total X i N f g ∧
  X.pair i N f g = (RealPair X i N f g v (Q.tr.β i N):ℂ) ∧
  (∀ β U, ((marked X i N f g v).W β U:ℂ) =
      (Magnetic.gaugeDensity β U : ℂ) * source X N f g U) ∧
  (marked X i N f g v).Stable y h ε ∧ Physical (X.lattice N) true y h ε

theorem pair_disk (v : Marked.Profiles X.d f g) (z : f ≠ 0) (b : g ≠ 0)
    (a : Tendsto s atTop atTop) (r : 0 ≤ R)
    (w : ∀ᶠ j in atTop, 0 ≤ u j ∧ u j ≤ 1/4) (t : Summable fun j => (u j)^2) :
    ∀ᵐ x ∂volume.restrict (Set.Icc 0 R),
      ∀ i, 2*X.d ≤ Q.tr.side i → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ᶠ j in atTop, FixedPair X i (s j) f g v (Q.tr.β i (s j)+x)
        (radius (X.size (s j)) (Q.tr.β i (s j)) (u j)) ε := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases e : 2*X.d ≤ Q.tr.side i
  · obtain ⟨C,D,p,q,l⟩ := both_warm v z b e
    let F := fun (j : ℕ) (x : ℝ) => Q.tr.β i (s j)+x
    have d : ∀ j, rises 0 R 1 (F j) := by
      intro j x _ y _ _
      unfold F
      linarith
    have k : ∀ᶠ j in atTop, 2 ≤ F j 0 ∧ 0 ≤ u j ∧ u j ≤ 1/4 := by
      simp only [F,add_zero]
      exact (a.eventually ((running Q.tr i).eventually_ge_atTop 2)).and w
    have m := warm_stable (fun j => marked X i (s j) f g v) r zero_lt_one d k t p
      ((a.eventually l).mono (fun j y => by simpa only [F,add_zero] using y.2.1))
    have n := warm_stable (fun j => vacuumLaw (X.lattice (s j)) true) r zero_lt_one d k t q
      ((a.eventually l).mono (fun j y => by simpa only [F,add_zero] using y.2.2))
    filter_upwards [m,n] with x h j
    intro _ ε y g
    filter_upwards [h ε y g,j ε y g,a.eventually l] with N f₁ f₂ f₃
    simp only [F,add_zero] at f₁ f₂
    exact ⟨f₃.1,realPair_eq v f₃.1 e,marked_undivided v f₃.1,f₁,physical _ _ f₂⟩
  exact .of_forall fun _ y => (e y).elim

end TiltLaw

end ExactContacts.Curvature
