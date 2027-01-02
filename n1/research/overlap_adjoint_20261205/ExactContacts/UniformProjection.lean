import ExactContacts.SmoothProjection

/-!
# An operator norm estimate for the original zero modes at every even size
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

theorem uniform_projection (s : Selection) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Even n →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ η → ∀ U : Config n,
    (∀ l i j, ‖fundamental (U l) i j -
        fundamental (XuGap.MagneticGrid.reference s.ε n l) i j‖ ≤ ρ/(‖linkMatrix‖+1)/n) →
    ‖planeProj (actualModes U) - planeProj (continuumSpace s)‖ ≤
      doubledRate s (fineCost*uniform_color.choose*chartPrice s)*(n:ℝ)⁻¹ +
        4*((1536/s.ε)*meshSlope*ρ) := by
  obtain ⟨M,_,w⟩ := narrow_exists s
  obtain ⟨N,q⟩ := small_lift (M:ℝ)⁻¹ (chartPrice s)
  refine ⟨(M:ℝ)⁻¹,w.1,?_⟩
  filter_upwards [even_onset s w,doubled_onset s,eventually_ge_atTop N] with n g d a
  intro _ e ρ r h A t
  exact physical_projection r ((g e).shrink h r.le) (shrink_chart (q n a) h)
    (d e) (entry_patch r t)

theorem quadratic_radius (s : Selection) (B : ℝ) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Even n → ∀ U : Config n,
    (∀ l i j, ‖fundamental (U l) i j -
        fundamental (XuGap.MagneticGrid.reference s.ε n l) i j‖ ≤ B/(n:ℝ)^2) →
    ‖planeProj (actualModes U) - planeProj (continuumSpace s)‖ ≤
      (doubledRate s (fineCost*uniform_color.choose*chartPrice s) +
        4*((1536/s.ε)*meshSlope*(B*(‖linkMatrix‖+1)))) / n := by
  obtain ⟨η,p,v⟩ := uniform_projection s
  have a := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul
    (B*(‖linkMatrix‖+1))
  rw [mul_zero] at a
  filter_upwards [v,a.eventually_lt_const p] with n f z
  intro _ e A t
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : 0 < ‖linkMatrix‖+1 := by positivity
  refine le_trans (f e _ (by positivity : 0 < B*(‖linkMatrix‖+1)*(n:ℝ)⁻¹)
    z.le A fun l i j => (t l i j).trans_eq ?_) (le_of_eq ?_)
  · field_simp; ring
  · ring

end ExactContacts.Marked
