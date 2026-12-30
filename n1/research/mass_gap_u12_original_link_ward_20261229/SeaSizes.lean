import XuGap.SeaExperiment
import XuGap.SeaReplace

/-!
# Primitive length and test budgets

A bounds the physical rows, R the comparison rows, C the intact
contacts. L caps each test, while γ sets its gain at small height.
For a physical cutoff b and amplitude L > 0 one can take γ = a b / L.
The bounds are required only almost everywhere for the original law.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

structure Sizes where
  A : ℝ
  R : ℝ
  C : ℝ
  L : ℝ
  γ : ℝ
  radius : 0 ≤ A
  reference : 0 ≤ R
  nested : R ≤ A
  contact : 0 ≤ C
  cap : 0 ≤ L
  scale : 0 < γ

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω] (S : Experiment n I Ω) (p : Sizes)

def Sizes.M := max 1 (p.γ⁻¹ * p.A^2)
def Sizes.δ := p.γ⁻¹ * p.R^2
def Experiment.crude := S.m⁻¹ * p.A^2 + p.C

theorem Sizes.large : 1 ≤ p.M := le_max_left _ _
theorem Sizes.small_nonneg : 0 ≤ p.δ := mul_nonneg (inv_nonneg.mpr p.scale.le) (sq_nonneg _)

theorem Experiment.crude_nonneg : 0 ≤ S.crude p :=
  add_nonneg (mul_nonneg (inv_nonneg.mpr S.pos.le) (sq_nonneg _)) p.contact

structure Experiment.Fits (U : Ω) : Prop where
  physical : ∀ i, len (S.r i U) ≤ p.A
  comparison : ∀ i, len (S.t i U) ≤ p.R
  contacts : ∀ i j, ‖S.rest U i j‖ ≤ p.C
  peak : ∀ i j x, 0 ≤ x → x ≤ 1 → ‖S.w i j U x‖ ≤ p.L
  high : ∀ i j x, 0 ≤ x → x ≤ 1 → p.γ * ‖S.w i j U x‖ ≤ height S.m x

def Experiment.diff (i : I) (U : Ω) := S.r i U - S.t i U

theorem len_sub {J : Type} [Fintype J] (u v : J → ℂ) : len (u-v) ≤ len u + len v := by
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _) (len_nonneg _))
  have h := Window.sum_endpoint Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖)
    (len_sq u).ge (len_sq v).ge (len_nonneg _) (len_nonneg _)
  rw [len_sq,add_sq]
  calc
    _ ≤ ∑ j, (‖u j‖ + ‖v j‖)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ _ := by
      simp only [add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
      rw [len_sq,len_sq]
      gcongr

variable {S p} {U : Ω} (F : S.Fits p U)

theorem Experiment.Fits.difference (F : S.Fits p U) (i : I) :
    len (S.diff i U) ≤ p.A + p.R :=
  (len_sub _ _).trans (add_le_add (F.physical i) (F.comparison i))

include F

theorem Experiment.Fits.pair (hu : gaugeDensity S.β (S.D.link U) ≠ 0) (i j : I) :
    ‖S.lineAt U i j‖ ≤ S.crude p := by
  apply (norm_add_le _ _).trans
  apply add_le_add _ (F.contacts i j)
  apply (uncut_cost (S.D.link U) hu (seaHeights (S.D.link U) hu) S.pos S.small (S.r i U) (S.r j U)).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (F.physical i) (F.physical j) (len_nonneg _) p.radius)
    (inv_nonneg.mpr S.pos.le)

theorem Experiment.Fits.word (hu : gaugeDensity S.β (S.D.link U) ≠ 0) (d : ℕ)
    (l : List I) (hl : l.length ≤ d) : ‖(S.draw U).full l‖ ≤ price (S.crude p) d :=
  (pairs_cost (S.lineAt U) (S.lineAt U) (S.crude_nonneg p) le_rfl
    (F.pair hu) (F.pair hu) (by intro i j; rw [sub_self,norm_zero]) d l hl).1

#print axioms XuGap.Measured.Sea.Sizes
#print axioms XuGap.Measured.Sea.Sizes.M
#print axioms XuGap.Measured.Sea.Sizes.δ
#print axioms XuGap.Measured.Sea.Experiment.crude
#print axioms XuGap.Measured.Sea.Sizes.large
#print axioms XuGap.Measured.Sea.Sizes.small_nonneg
#print axioms XuGap.Measured.Sea.Experiment.crude_nonneg
#print axioms XuGap.Measured.Sea.Experiment.Fits
#print axioms XuGap.Measured.Sea.Experiment.diff
#print axioms XuGap.Measured.Sea.len_sub
#print axioms XuGap.Measured.Sea.Experiment.Fits.difference
#print axioms XuGap.Measured.Sea.Experiment.Fits.pair
#print axioms XuGap.Measured.Sea.Experiment.Fits.word

end XuGap.Measured.Sea
