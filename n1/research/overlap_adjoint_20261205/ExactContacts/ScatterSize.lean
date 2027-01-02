import ExactContacts.ScatterRead

/-!
# Two-sided integrated control of the clover correction at every lattice site
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb

theorem scatter_small {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ x : Site b.n,
      (∫ U in {U | C * (β+1) * scatter U x 0 1 ≤ 1},
        weight false β U ∂linkMeasure b.n) ≤ ε * mass false b.n β := by
  obtain ⟨C,c,N,t⟩ := contact_small 14 p
  refine ⟨C/16,by positivity,max 4 N,?_⟩
  intro b i β g k x
  have s := t b (by omega) β g k 1 one_pos x _ (adjusted_dim 1 0 1 1 0).1
    (-(1 ^ (-7 : ℝ) : ℝ) * (3/4:ℂ))
  simp_rw [scatter_read_norm (by omega : 4 ≤ b.n) one_pos,Real.one_rpow,one_mul] at s
  convert s using 3
  ext U
  simp only [Set.mem_setOf]
  ring_nf

theorem scatter_lower :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ x : Site b.n,
      mass false b.n β ≤
        C * (β+1) * ∫ U, scatter U x 0 1 * weight false β U ∂linkMeasure b.n := by
  obtain ⟨C,c,N,t⟩ := contact_lower 14
  refine ⟨C/16,by positivity,max 4 N,?_⟩
  intro b i β g k x
  have s := t b (by omega) β g k 1 one_pos x _ (adjusted_dim 1 0 1 1 0).1
    (-(1 ^ (-7 : ℝ) : ℝ) * (3/4:ℂ))
  simp_rw [scatter_read_norm (by omega : 4 ≤ b.n) one_pos,Real.one_rpow,one_mul,
    div_mul_eq_mul_div,integral_div] at s
  exact s.trans_eq (by ring)

end ExactContacts.Fluctuation
