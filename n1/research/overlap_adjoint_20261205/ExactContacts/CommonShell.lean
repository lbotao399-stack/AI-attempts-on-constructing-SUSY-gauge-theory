import ExactContacts.VacuumShell
import ExactContacts.PairRatio

/-!
# One action window pays for both vacua and every nonzero positive separated pair
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {q B L : ℝ}

def vacuum_test (q B L : ℝ) : Prop :=
  ∃ M, ∀ b : Geometry, M ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P Q : Bool,
    B^(b.n^4) * removed P b.n β L ≤ q^(b.n^4) * mass Q b.n β

def pair_test (q B L : ℝ) : Prop :=
  ∀ {P : Programme} {X : Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → 1 ≤ P.tr.β i N →
      P.tr.β i N ≤ (X.size N:ℝ)^2 → ∀ Y : Bool,
      B^((X.size N)^4) * removed Y (X.size N) (P.tr.β i N) L ≤
        q^((X.size N)^4)*Marked.total X i N f g

theorem common_shell (p : 0 < q) (v : 0 < B) :
    ∃ L : ℝ, 1 ≤ L ∧ vacuum_test q B L ∧ pair_test q B L := by
  obtain ⟨c,h,M,u⟩ := vacuum_floor
  obtain ⟨d,z,f⟩ := pair_floor
  have a := lt_min h z
  obtain ⟨L,l,N,e⟩ := shell (show 0 < q*min c d/B by positivity)
  refine ⟨L,l,⟨max M N,?_⟩,?_⟩
  · intro b j β w k P Q
    apply pay p v _ (e _ (by omega) β w k P)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (min_le_left _ _) _)
      (scale_pos _ (zero_le_one.trans w)).le).trans (u b (by omega) β (zero_le_one.trans w) k Q)
  intro P X F G t x y
  filter_upwards [(size_tends X).eventually (eventually_ge_atTop N),f t x y] with n j r
  intro i b w k Y
  apply pay p v _ (e _ j _ w k Y)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (min_le_right _ _) _)
      (scale_pos _ (zero_le_one.trans w)).le).trans
  rw [scale,mul_right_comm]
  exact r i b k

end ExactContacts.Curvature
