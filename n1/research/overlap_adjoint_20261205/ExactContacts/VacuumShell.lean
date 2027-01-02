import ExactContacts.VacuumFloor

/-!
# Exponential control relative to either physical massless vacuum
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {q B : ℝ}

def removed (P : Bool) (n : ℕ) [NeZero n] (β L : ℝ) :=
  ∫ U in outside P n β L, bare P β U ∂linkMeasure n

theorem vacuum_shell (p : 0 < q) (v : 0 < B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P Q : Bool,
      B^(b.n^4) * removed P b.n β L ≤ q^(b.n^4) * mass Q b.n β := by
  obtain ⟨c,h,M,u⟩ := vacuum_floor
  obtain ⟨L,l,N,e⟩ := shell (show 0 < q*c/B by positivity)
  exact ⟨L,l,max M N,fun b j β w k P Q =>
    pay p v (u b (by omega) β (zero_le_one.trans w) k Q) (e _ (by omega) β w k P)⟩

theorem ignored_weight (b : Geometry) (P : Bool) (β L : ℝ) :
    (∫ U in outside P b.n β L, weight P β U ∂linkMeasure b.n) ≤ removed P b.n β L :=
  setIntegral_mono_ae (weight_int b P β).integrableOn (bare_int P β).integrableOn
    (.of_forall (weight_bare b.even P β))

theorem vacuum_tails (p : 0 < q) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P : Bool,
      (∫ U in outside P b.n β L, weight P β U ∂linkMeasure b.n) ≤
        q^(b.n^4) * mass P b.n β := by
  obtain ⟨L,l,N,h⟩ := vacuum_shell p zero_lt_one
  refine ⟨L,l,N,fun b j β w k P => (ignored_weight b P β L).trans ?_⟩
  simpa only [one_pow,one_mul] using h b j β w k P P

end ExactContacts.Curvature
