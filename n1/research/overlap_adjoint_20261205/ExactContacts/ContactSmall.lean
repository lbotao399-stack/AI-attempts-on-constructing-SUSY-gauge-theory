import ExactContacts.ContactClass
import ExactContacts.StripeRange
import ExactContacts.VisibleTest

/-!
# Uniform small-ball bound under the full massless antiperiodic measure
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

theorem contact_small (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 →
      ∀ a : ℝ, 0 < a → ∀ (x : Site b.n) (P : Raw), P ∈ rawDim d → ∀ z : ℂ,
      (∫ U in {U | C * (β+1) * ‖defect a x P z U‖ ≤ a ^ (-7 : ℝ)},
        weight false β U ∂linkMeasure b.n) ≤ ε * mass false b.n β := by
  obtain ⟨C,c,N,t⟩ := visible_small (max 14 d) (max 14 d/2+2) p
  refine ⟨8*C,by positivity,max 4 N,?_⟩
  intro b i β g k a ha x P q z
  have hn : 4 ≤ b.n := by omega
  have v : 0 < β := zero_lt_one.trans_le g
  obtain ⟨m,l⟩ := defect_control hn ha x z q
  have y := defect_visible hn b.even ha (Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1)) x P z
  rw [Real.sq_sqrt (by positivity)] at y
  have s := t b (by omega) β _ g k (by positivity : 0 < a ^ (-7 : ℝ) / (8*(β+1))) x
    (defect_continuous hn ha x P z) m l y
  have e : {U | 8*C * (β+1) * ‖defect a x P z U‖ ≤ a ^ (-7 : ℝ)} =
      {U | C * ‖defect a x P z U‖ ≤ a ^ (-7 : ℝ) / (8*(β+1))} := by
    ext U
    simp only [Set.mem_setOf,le_div_iff₀ (by positivity : 0 < 8*(β+1))]
    ring_nf
  rwa [e]

end ExactContacts.Fluctuation
