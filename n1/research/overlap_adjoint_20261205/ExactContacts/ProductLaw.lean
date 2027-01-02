import ExactContacts.ProductMass
import ExactContacts.PairShell

/-!
# A common threshold for both physical vacua, the saturated pairs and dominated insertions
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature LatticeGap.Xi Radial

def product_test (d m : ℕ) (q H L : ℝ) (n : ℕ) [NeZero n] (β A : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (x : Site n) (F : Site n → Config n → ℂ),
    localFamily d m β r x F → ∀ (P : Bool) (W : Config n → ℝ), Integrable W (linkMeasure n) →
      (∀ U, W U ≤ H^(n^4)*bare P β U) →
      (∫ U in thin P F r L, W U ∂linkMeasure n) ≤ q^(n^4)*A

def vacuum_product (d m : ℕ) (q H L : ℝ) : Prop :=
  ∃ M, ∀ b : Geometry, M ≤ b.n → ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 →
    ∀ P : Bool, product_test d m q H L b.n β (mass P b.n β)

def pair_product (d m : ℕ) (q H L : ℝ) : Prop :=
  ∀ {P : Programme} {X : Auxiliary P} {f g : GoT.Test},
    Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → 1 ≤ P.tr.β i N →
      P.tr.β i N ≤ (X.size N:ℝ)^2 →
      product_test d m q H L (X.size N) (P.tr.β i N) (Marked.total X i N f g)

theorem common_product (d m : ℕ) {q H : ℝ} (p : 0 < q) (v : 0 < H) :
    ∃ L : ℝ, 1 ≤ L ∧ vacuum_product d m q H L ∧ pair_product d m q H L := by
  obtain ⟨c,h,M,u⟩ := vacuum_floor
  obtain ⟨a,z,f⟩ := pair_floor
  have b := lt_min h z
  obtain ⟨L,l,e⟩ := product_mass d m p v b
  refine ⟨L,l,⟨max M (2*m+2),?_⟩,?_⟩
  · intro t j β w k P r x y F g Q
    apply e t.n (by omega) β w k r x y F g Q
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le (min_le_left _ _) _)
      (scale_pos _ (zero_le_one.trans w)).le).trans (u t (by omega) β (zero_le_one.trans w) k P)
  intro P X D G t x y
  filter_upwards [(Marked.size_tends X).eventually (eventually_gt_atTop (2*m+1)),f t x y] with n j u
  intro i a₀ w k r z y F g Q
  apply e _ j _ w k r z y F g Q
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le (min_le_right _ _) _)
      (scale_pos _ (zero_le_one.trans w)).le).trans
  rw [Curvature.scale,mul_right_comm]
  exact u i a₀ k

end ExactContacts.Fluctuation
