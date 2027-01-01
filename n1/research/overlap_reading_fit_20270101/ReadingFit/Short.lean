import ReadingFit.Prices
import ColumnTwist.Supply

/-! Short distance (8) on the full list. The specified incoming columns may use any normalized covariant start. The field to be matched uses the regular projected Wick start. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (T : Tests X V)
variable {B D : Family V X} {s : ℕ}

open LatticeGap (Raw Label)
open LatticeCharacter ColumnTwist MeasureTheory

theorem Tests.short (h : T.works B s) (g : T.symmetry B s) (j : d ≤ s)
    (x : Responses X) {z : Inputs V true d}
    (m : readings T.read true d (spanMap (T.build B s) true d z) = readings T.read true d x) :
    fit T.read (T.build B s) true d (T.act x) = T.charge true d z := by
  obtain ⟨q,v⟩ := T.all_on h g j true
  rw [T.coefficients q v,q.unique.mp m]

variable {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    (μ : Measure Ω) (S : Ω → Stencil Q) {J : Label →ₗ[ℂ] Raw}
    (F : Raw →ₗ[ℂ] Responses X)

def start (J : Label →ₗ[ℂ] Raw) : Label →ₗ[ℂ] Responses X :=
  F.comp (field (averaged μ S) J)

theorem Tests.wick_start (a : WeightTurn.Lift J)
    (u : ∀ x, F (rawQuarter x) = T.act (F x)) (v : Label) :
    start μ S F J (lQuarter v) = T.act (start μ S F J v) := by
  simp only [start,LinearMap.comp_apply,label_turn (cover_balance μ S) a,u]

theorem Tests.eight (h : T.works B s) (g : T.symmetry B s) (j : d ≤ s)
    (a : WeightTurn.Lift J) (u : ∀ x, F (rawQuarter x) = T.act (F x))
    (C : Label → Inputs V true d)
    (m : ∀ v, readings T.read true d (spanMap (T.build B s) true d (C v)) =
        readings T.read true d (start μ S F J v)) (v : Label) :
    C (lQuarter v) = T.charge true d (C v) := by
  obtain ⟨q,_⟩ := T.all_on h g j true
  rw [q.unique.mp (m (lQuarter v)), T.wick_start μ S F a u]
  exact T.short h g j _ (m v)

end ReadingFit

#print axioms ReadingFit.Tests.short
#print axioms ReadingFit.Tests.wick_start
#print axioms ReadingFit.Tests.eight
