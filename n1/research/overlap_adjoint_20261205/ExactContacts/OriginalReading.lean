import ExactContacts.ShrinkingAverage
import ExactContacts.StrictPair

/-!
# The original magnetic pair on the shrinking chart
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}

def originalDensity (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) (U : Config (X.size N)) : ℂ :=
  (Magnetic.gaugeDensity (P.tr.β i N) U : ℂ) *
    Magnetic.berezin U 0 (X.plus i N f U * X.plus i N g U)

theorem original_reading (s : Profiles X.d f g) {i : ℕ} (b : 2*X.d ≤ P.tr.side i)
    (N : ℕ) (U : Config (X.size N)) :
    originalDensity X i N f g U = Complex.ofReal ((X.Z i N * P.tr.a N)^2) *
      sampledPair (folded X.d f) (folded X.d g) (P.tr.β i N) U := by
  rw [originalDensity,aligned_pair X b N f (s.sep.1 f (by simp)).2,
    aligned_pair X b N g (s.sep.1 g (by simp)).2,density_eq,← native_density s,
    nativePair,sampledPair,barePair,barePair,Complex.ofReal_one,one_pow,one_mul,Complex.ofReal_pow,
    mul_left_comm]
  rfl

theorem original_integral (s : Profiles X.d f g) {i : ℕ} (b : 2*X.d ≤ P.tr.side i)
    (N : ℕ) (μ : Measure (Config (X.size N))) :
    (∫ U, originalDensity X i N f g U ∂μ) /
        Complex.ofReal ((X.Z i N * P.tr.a N)^2 * ∫ U, sectorDensity (P.tr.β i N) U ∂μ) =
      (∫ U, sampledPair (folded X.d f) (folded X.d g) (P.tr.β i N) U ∂μ) /
        Complex.ofReal (∫ U, sectorDensity (P.tr.β i N) U ∂μ) := by
  rw [funext (original_reading s b N),integral_const_mul,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (scale_pos X i N).ne')]

def shrinkingPatch (p : PatchChoice) (n : ℕ) [NeZero n] :=
  patch (XuGap.MagneticGrid.reference p.s.ε n) ((n:ℝ)⁻¹ / n)

set_option maxHeartbeats 800000 in
theorem original_limit (s : Profiles X.d f g) (p : PatchChoice)
    {x y : CellSpace} (v : FixedLines p.s x y) (i : ℕ → ℕ)
    (b : ∀ᶠ N in atTop, 2*X.d ≤ P.tr.side (i N)) :
    (∀ᶠ N in atTop, 0 < (X.Z (i N) N * P.tr.a N)^2 *
      ∫ U in shrinkingPatch p (X.size N), sectorDensity (P.tr.β (i N) N) U ∂linkMeasure (X.size N)) ∧
    Tendsto (fun N => (∫ U in shrinkingPatch p (X.size N),
        originalDensity X (i N) N f g U ∂linkMeasure (X.size N)) /
        Complex.ofReal ((X.Z (i N) N * P.tr.a N)^2 *
          ∫ U in shrinkingPatch p (X.size N), sectorDensity (P.tr.β (i N) N) U ∂linkMeasure (X.size N)))
      atTop (𝓝 (continuumPair (folded X.d f) (folded X.d g) x y)) := by
  letI (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  obtain ⟨d,e⟩ := shrinking_reading p X.lattice (size_tends X)
    (fun N => P.tr.β (i N) N) (fun _ => P.tr.β_nonneg _ _)
    (fun N => (linkMeasure (X.size N)).restrict (shrinkingPatch p (X.size N)))
    (fun N => patch_volume _ (NeZero.pos (X.size N)))
    (fun N => (X.size N:ℝ)⁻¹)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (size_tends X)).inv_tendsto_atTop
    (.of_forall fun _ => ae_restrict_mem (patch_measurable _ _)) (folded X.d f) (folded X.d g) v
  exact ⟨d.mono fun N a => mul_pos (scale_pos X _ N) a,
    e.congr' (b.mono fun N h => (original_integral s h N _).symm)⟩

end ExactContacts.Marked
