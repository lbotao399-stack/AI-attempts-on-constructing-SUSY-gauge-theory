import ChargeMaximal

/-!
# Maximal products on the original Hilbert space from a norm identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

theorem closed_composite {A B : Ops D} (a : reducesEnergy s A) (b : reducesEnergy s B)
    {x y z : H} (h : (x,y) ∈ B.unbounded.closure.graph)
    (k : (y,z) ∈ A.unbounded.closure.graph) :
    (x,z) ∈ (A*B).unbounded.closure.graph := by
  apply (cut_graph (reduce_product a b) x z).mpr
  intro n
  have e : B.act (s.cut.core (Nat.cast_nonneg n) x) = s.cut.core (Nat.cast_nonneg n) y :=
    Subtype.ext ((cut_graph b x y).mp h n)
  change (A.act (B.act (s.cut.core (Nat.cast_nonneg n) x)) : H) = _
  rw [e]
  exact (cut_graph a y z).mp k n

theorem closed_product {A : Ops D} (a : reducesEnergy s A) (b : reducesEnergy s A.dagger)
    (x z : H) :
    (x,z) ∈ (A.dagger*A).unbounded.closure.graph ↔
    ∃ y : H, (x,y) ∈ A.unbounded.closure.graph ∧
      (y,z) ∈ A.unbounded.closure.adjoint.graph := by
  rw [maximal_dagger a]
  constructor
  · intro hx
    have h := (cut_graph (reduce_product b a) x z).mp hx
    have dom : x ∈ A.unbounded.closure.domain := by
      apply (cut_squares a x).mpr
      refine ⟨‖x‖*‖z‖,fun n => ?_⟩
      let v := s.cut.core (Nat.cast_nonneg n) x
      have hu : (A.dagger.act (A.act v) : H) = s.P n z := h n
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),A.pair]
      change (⟪s.P n x,(A.dagger.act (A.act v) : H)⟫_ℂ).re ≤ _
      rw [hu]
      exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul (s.cut.core_contract (Nat.cast_nonneg n) x)
          (s.cut.core_contract (Nat.cast_nonneg n) z) (norm_nonneg _) (norm_nonneg _))
    obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp dom
    refine ⟨y,hy,(cut_graph b y z).mpr fun n => ?_⟩
    have e : A.act (s.cut.core (Nat.cast_nonneg n) x) = s.cut.core (Nat.cast_nonneg n) y :=
      Subtype.ext ((cut_graph a x y).mp hy n)
    rw [← e]
    exact h n
  rintro ⟨y,h,k⟩
  exact closed_composite b a h k

theorem closed_square {A : Ops D} (a : reducesEnergy s A) (h : A.dagger = A)
    (x z : H) :
    (x,z) ∈ (A*A).unbounded.closure.graph ↔
    ∃ y : H, (x,y) ∈ A.unbounded.closure.graph ∧ (y,z) ∈ A.unbounded.closure.graph := by
  have k := closed_product a (by rw [h]; exact a) x z
  rw [maximal_dagger a,h] at k
  exact k

#print axioms XuGap.EnergyUnits.closed_composite
#print axioms XuGap.EnergyUnits.closed_product
#print axioms XuGap.EnergyUnits.closed_square

end EnergyUnits
end XuGap
