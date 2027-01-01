import ExactContacts.MassMinor
import ExactContacts.SpectralPair

/-!
# Exact two-insertion square-root formula, including all singular strata
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped ComplexOrder

omit [NeZero n] in
theorem switched_continuous (s : Finset (Slot n)) :
    Continuous fun D : Op n => magnitude (switched D s) := by
  have h : Continuous fun D : Op n => switched D s := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [switch_row]
    by_cases a : i ∈ s
    · simp only [if_pos a,Matrix.sub_apply]
      exact continuous_const.sub ((continuous_apply _).comp (continuous_apply _))
    simp only [if_neg a]
    exact (continuous_apply _).comp (continuous_apply _)
  exact h.matrix_det.norm.sqrt

theorem complex_norm_copy {z : ℂ} (h : 0 ≤ z) : (‖z‖ : ℂ) = z := by
  have t := Complex.nonneg_iff.mp h
  have e : (z.re : ℂ) = z := Complex.ext rfl t.2
  exact (congrArg (fun x : ℂ => (‖x‖:ℂ)) e.symm).trans
    ((congrArg Complex.ofReal (Complex.norm_of_nonneg t.1)).trans e)

variable (b : Geometry) {β : ℝ} {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {p q : Point b.n} (d : p ≠ q) {m : ℝ}
include h d

theorem switched_positive_mass (u : 0 < m) (v : m ≤ 1) :
    gaussian (charge * deformed (Magnetic.overlap U) m) (mark p * mark q) =
      (magnitude (switched (deformed (Magnetic.overlap U) m) (rowSet (doubleRows p q))) : ℂ) := by
  obtain ⟨F,r⟩ := massive_resolvent h u v
  rw [formula r d,mass_value b h u v]
  have a := complex_norm_copy (minor_nonneg r u.le v p q)
  unfold magnitude
  rw [resolvent_minor r d,norm_mul,norm_pow,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Complex.ofReal_mul,a]

theorem switched_reading (u : 0 ≤ m) (v : m ≤ 1) :
    gaussian (charge * deformed (Magnetic.overlap U) m) (mark p * mark q) =
      (magnitude (switched (deformed (Magnetic.overlap U) m) (rowSet (doubleRows p q))) : ℂ) := by
  rcases u.eq_or_lt with e|e
  · subst m
    have f := (continuous_mass (Magnetic.overlap U) (mark p * mark q)).tendsto (0:ℝ)
    have g := (Complex.continuous_ofReal.comp
      ((switched_continuous (rowSet (doubleRows p q))).comp
        (deformed_cont (Magnetic.overlap U)))).tendsto (0:ℝ)
    refine tendsto_nhds_unique ((f.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).congr'
      ?_) (g.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t a b'
    exact switched_positive_mass b h d a (le_of_lt b')
  exact switched_positive_mass b h d e v

theorem singular_reading :
    magnitude (switched (Magnetic.overlap U) (rowSet (doubleRows p q))) =
      twoWeight (Magnetic.overlap U) p q := by
  have t := switched_reading b h d le_rfl zero_le_one
  rwa [deformed_zero,spectral_pair b h d,Complex.ofReal_inj,eq_comm] at t

end ExactContacts.Marked
