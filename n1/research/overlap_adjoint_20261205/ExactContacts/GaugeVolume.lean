import ExactContacts.GaugeTree

/-!
# Removing all tree powers of the one-link Haar volume
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm

variable (U : Config n) {r : ℝ}

def linkFraction (r : ℝ) := gaugeHaar.real (linkBall 1 r)

theorem link_positive (h : 0 < r) : 0 < linkFraction r :=
  ENNReal.toReal_pos ((linkBall_open _ _).measure_pos gaugeHaar
    ⟨1,by simp [linkBall,h]⟩).ne' (measure_ne_top _ _)

theorem link_nonneg (r : ℝ) : 0 ≤ linkFraction r := measureReal_nonneg

theorem link_unit (r : ℝ) : linkFraction r ≤ 1 := by
  rw [linkFraction,← measureReal_univ_eq_one (μ:=gaugeHaar)]
  exact measureReal_mono (Set.subset_univ _)

omit [NeZero n] in
theorem patch_count (r : ℝ) :
    (linkMeasure n).real (patch U r) = linkFraction r ^ (4*n^4) := by
  have a : Fintype.card (Link n) = 4*n^4 := by simp [Link,Site]; ring
  rw [patch_mass,← a,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_congr rfl fun _ _ => linkBall_equal _ 1 r

variable (f : Config n → ℝ) (a : Integrable f (linkMeasure n)) (p : ∀ A, 0 ≤ f A)
  (e : ∀ g A, f (gaugeMove g A) = f A)
include a p e

theorem tree_ceiling (r : ℝ) :
    ∫ A in patch U r, f A ∂linkMeasure n ≤
      linkFraction r ^ (n^4-1) * ∫ A, f A ∂linkMeasure n := by
  rw [linkFraction,← tree_integral U r f a e]
  exact setIntegral_mono_set a.integrableOn (.of_forall p)
    (.of_forall fun _ v => patch_tree U r v)

theorem tree_floor (h : 0 < r) {b : ℝ} (u : ∀ A ∈ patch U r, b ≤ f A) :
    linkFraction r ^ (3*n^4 + 1) * b ≤ ∫ A, f A ∂linkMeasure n := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have w := setIntegral_mono_on (μ:=linkMeasure n) (f:=fun _ => b)
    (integrable_const _).integrableOn a.integrableOn (patch_measurable _ _) u
  rw [setIntegral_const,smul_eq_mul,patch_count] at w
  apply le_of_mul_le_mul_left _ (pow_pos (link_positive h) (n^4-1))
  rw [← mul_assoc,← pow_add,show n^4 - 1 + (3*n^4+1) = 4*n^4 by
    have t := pow_pos (NeZero.pos n) 4
    omega]
  exact w.trans (tree_ceiling U f a p e r)

end ExactContacts.Marked
