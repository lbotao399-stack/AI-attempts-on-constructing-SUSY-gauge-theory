import ExactContacts.PairMeasurable

/-!
# Uniform control on inverse images of product balls
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
open Marked
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

def distortion : ℝ := 128^3 * 5832

theorem distortion_positive : 0 < distortion := by norm_num [distortion]

theorem single_price {k : ℕ} (l : 0 < k) :
    linkFraction (16*(k:ℝ)⁻¹) ≤ distortion * linkFraction (k:ℝ)⁻¹ := by
  have p : 0 < (k:ℝ) := by exact_mod_cast l
  refine (link_upper (by positivity : 0 < 16*(k:ℝ)⁻¹)).trans ?_
  calc
    _ = distortion * ((1/5832:ℝ)*(k:ℝ)⁻¹^3) := by unfold distortion; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_ball k l 1) distortion_positive.le

variable (V W : Config n) (h : t ∈ Icc (1/4:ℝ) 1) (e : r ≤ 1/4)
include h e

theorem source_fits (p : (sourceBall V W t ε ∩ patch 1 r).Nonempty) (u : ε ≤ r) :
    W ∈ patch V (4*r) ∧ ∃ U : Config n, sourceBall V W t ε ∩ patch 1 r ⊆ patch U (16*ε) := by
  obtain ⟨U,j,z⟩ := p
  have y := j
  rw [sourceBall,mem_setOf] at y
  refine ⟨moved_near (U:=U) (W:=W) h e V z y u,U,?_⟩
  intro Y b
  exact moved_fibres (V:=V) (Y:=W) (U:=Y) (W:=U) h e b.2 z b.1 j

theorem source_bound {k : ℕ} (l : 0 < k) (u : (k:ℝ)⁻¹ ≤ r) :
    ((linkMeasure n).restrict (patch 1 r)).real (sourceBall V W t (k:ℝ)⁻¹) ≤
      (patch V (4*r)).indicator
        (fun _ => (distortion * linkFraction (k:ℝ)⁻¹)^(4*n^4)) W := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  rw [measureReal_restrict_apply (source_measurable V W t _)]
  rcases (sourceBall V W t (k:ℝ)⁻¹ ∩ patch 1 r).eq_empty_or_nonempty with p|p
  · rw [p,measureReal_empty]
    exact Set.indicator_nonneg (fun _ _ => pow_nonneg (mul_nonneg distortion_positive.le
      (link_nonneg _)) _) _
  obtain ⟨a,U,s⟩ := source_fits V W h e p u
  rw [Set.indicator_of_mem a]
  refine (measureReal_mono s).trans ?_
  rw [patch_count]
  exact pow_le_pow_left₀ (link_nonneg _) (single_price l) _

end ExactContacts.Radial
