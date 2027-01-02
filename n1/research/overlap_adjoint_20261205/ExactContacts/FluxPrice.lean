import ExactContacts.FluxSite

/-! # Sharp volume cancellation on every fixed or varying set of sites -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

def window (P : Bool) (s : Finset (Site n)) (A : Config n) :=
  ∑ x ∈ s, localDeficit P x A

theorem window_nonneg (P : Bool) (s : Finset (Site n)) (A : Config n) :
    0 ≤ window P s A := Finset.sum_nonneg fun _ _ => local_nonneg _ _ _

theorem window_integrable (b : Geometry) (P : Bool) (β : ℝ) (s : Finset (Site b.n)) :
    Integrable (fun A => window P s A * Curvature.weight P β A) (linkMeasure b.n) := by
  simp only [window,Finset.sum_mul]
  exact integrable_finset_sum _ fun x _ => local_integrable b P β x

theorem window_average (b : Geometry) (P : Bool) (β : ℝ) (s : Finset (Site b.n)) :
    (b.n:ℝ)^4 * (∫ A, window P s A * Curvature.weight P β A ∂linkMeasure b.n) =
      s.card * ∫ A, deficit P A * Curvature.weight P β A ∂linkMeasure b.n := by
  simp only [window,Finset.sum_mul]
  rw [integral_finset_sum _ fun x _ => local_integrable b P β x,Finset.mul_sum]
  simp only [local_integral b,Finset.sum_const,nsmul_eq_mul]

theorem window_range :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ (P : Bool) (s : Finset (Site b.n)),
    let I := ∫ A, window P s A * Curvature.weight P β A ∂linkMeasure b.n
    c * s.card * mass P b.n β ≤ β * I ∧ β * I ≤ C * s.card * mass P b.n β := by
  obtain ⟨c,C,p,q,N,u⟩ := physical_range
  refine ⟨c,C,p,q,N,?_⟩
  intro b l β k e P s
  have v := u b l β k e P
  have a := Curvature.positive b P (zero_le_one.trans k)
  rw [mean,mul_div_assoc',le_div_iff₀ a,div_le_iff₀ a] at v
  have z := window_average b P β s
  have r : 0 < (b.n:ℝ)^4 := pow_pos (by exact_mod_cast NeZero.pos b.n) _
  have m := mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg (α:=ℝ) s.card)
  have t := mul_le_mul_of_nonneg_left v.2 (Nat.cast_nonneg (α:=ℝ) s.card)
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ r
    linarith only [m,congrArg (β * ·) z]
  · apply le_of_mul_le_mul_left _ r
    linarith only [t,congrArg (β * ·) z]

end ExactContacts.FluxShift
