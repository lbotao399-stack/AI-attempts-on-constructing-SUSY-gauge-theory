import ExactContacts.GaugeVolume
import ExactContacts.InvariantDensity
import ExactContacts.TraceMargin

/-!
# Exact removal of the tree constraints in the original magnetic quotient
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} (X : Xi.Auxiliary P) (i N : ℕ)

def treeVacuum (U : Config (X.size N)) (r : ℝ) :=
  ∫ A in treePatch U r, twistedGauge (P.tr.β i N) A * emptyRead A ∂linkMeasure (X.size N)

def treeSpread (U : Config (X.size N)) (r d : ℝ) :=
  ∫ A in treePatch U r, spreadDensity (P.tr.β i N) d A ∂linkMeasure (X.size N)

variable (U : Config (X.size N)) (r : ℝ)

theorem tree_vacuum :
    treeVacuum X i N U r =
      linkFraction r ^ ((X.size N)^4-1) * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
  rw [treeVacuum,vacuum_on_links (X.lattice N).even]
  exact tree_integral U r _ (vacuum_integrable (P.tr.β_nonneg i N))
    (fun g A => vacuum_invariant (X.lattice N) g A _)

theorem tree_spread (d : ℝ) :
    treeSpread X i N U r d = linkFraction r ^ ((X.size N)^4-1) * spread (X.size N) (P.tr.β i N) d :=
  tree_integral U r _ (spread_integrable (X.lattice N) _ _)
    (fun g A => spread_invariant (X.lattice N) g A _ _)

theorem tree_nonzero (h : 0 < r) : 0 < treeVacuum X i N U r := by
  rw [tree_vacuum]
  exact mul_pos (pow_pos (link_positive h) _) (MagneticVacuum.original_pos X i N)

theorem tree_ratio (h : 0 < r) (d : ℝ) : treeSpread X i N U r d / treeVacuum X i N U r =
    spread (X.size N) (P.tr.β i N) d / (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
  rw [tree_spread,tree_vacuum,mul_div_mul_left _ _ (pow_pos (link_positive h) _).ne']

open MagneticVacuum

theorem signal_tree (V : ∀ _i N : ℕ, Config (X.size N)) (w : ℕ → ℕ → ℝ)
    (p : ∀ i N, 0 < w i N) : Signal X ↔
    ∃ d : ℝ, 0 < d ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
      b * treeVacuum X i N (V i N) (w i N) ≤
        (X.Z i N * P.tr.a N)^2 * treeSpread X i N (V i N) (w i N) d := by
  rw [signal_iff_spread,SpreadMargin]
  refine exists_congr fun d => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun _ => Iff.of_eq (congrArg Rectangles (funext fun j => funext fun l => propext ?_))
  rw [tree_vacuum,tree_spread,mul_left_comm b,mul_left_comm ((X.Z j l * P.tr.a l)^2),
    mul_le_mul_iff_of_pos_left (pow_pos (link_positive (p j l)) _)]

end ExactContacts.Marked
