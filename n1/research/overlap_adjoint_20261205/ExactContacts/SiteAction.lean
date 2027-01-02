import ExactContacts.SiteLaw
import ExactContacts.ReadLocal

/-!
# The plaquette contribution at one site and its actual interacting mean
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature LatticeMove
attribute [local instance] Radial.linkProb

def siteAction (x : Site n) (U : Config n) :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ‖1-plaquette U x μ ν‖^2/2 else 0

theorem site_nonneg (x : Site n) (U : Config n) : 0 ≤ siteAction x U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem site_cont (x : Site n) : Continuous (siteAction x) := by
  refine continuous_finset_sum _ fun μ _ => continuous_finset_sum _ fun ν _ => ?_
  split
  · exact ((continuous_const.sub (plaquette_continuous _ _ _)).norm.pow 2).div_const _
  exact continuous_const

theorem site_sum (U : Config n) : (∑ x, siteAction x U) = deficit false U := by
  rw [deficit_eq]
  rfl

theorem site_move_cost (τ : Move n) (x : Site n) (U : Config n) :
    siteAction (τ.site x) U = siteAction x (τ.cfg U) := by
  simp only [siteAction,τ.plaquette_cfg]

theorem site_integral (b : Geometry) (β : ℝ) (x : Site b.n) :
    (b.n:ℝ)^4 * (∫ U, siteAction x U * weight false β U ∂linkMeasure b.n) =
      ∫ U, deficit false U * weight false β U ∂linkMeasure b.n := by
  have e (y : Site b.n) := absolute_at b β siteAction (fun τ w _ => site_move_cost τ w) y x
  simp_rw [←site_sum,Finset.sum_mul]
  rw [integral_finset_sum]
  · simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card (Site b.n) = b.n^4
      by simp [Site]; ring,Nat.cast_pow]
  exact fun y _ => ((site_cont y).mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem site_mean :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ x : Site b.n,
      (β+1) * (∫ U, siteAction x U * weight false β U ∂linkMeasure b.n) ≤
        C * mass false b.n β := by
  obtain ⟨_,C,_,c,N,u⟩ := physical_range
  refine ⟨2*C,by positivity,N,?_⟩
  intro b i β p k x
  have h := (u b i β p k false).2
  rw [mean,←site_integral b β x,mul_div_assoc',div_le_iff₀ (positive b false (zero_le_one.trans p))] at h
  have j : 0 < b.n := NeZero.pos _
  have a := show 0 ≤ ∫ U, siteAction x U * weight false β U ∂linkMeasure b.n from
    integral_nonneg fun U => mul_nonneg (site_nonneg x U) (weight_nonneg _ _ _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (b.n:ℝ)^4)
  linarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p a) (pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) b.n) 4)]

end ExactContacts.Fluctuation
