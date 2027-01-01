import WardInterpolation.Vacuum
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Raw representatives and observable classes. A probe set may select
one subsequence, or the entire family. Identification with another null
space requires a separate argument. -/

noncomputable section
open Filter
open scoped Topology
namespace WardInterpolation

variable {L I : Type*} [AddCommGroup L] [Module ℂ L]
  (A : Observations L I) (S : Set I)

/-- Null labels for these separated insertions. -/
def invisible : Submodule ℂ L where
  carrier := {x | ∀ p ∈ S, observe A x p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy p hp
    rw [map_add, Pi.add_apply, hx p hp, hy p hp, add_zero]
  smul_mem' := by
    intro c x hx p hp
    rw [map_smul, Pi.smul_apply, hx p hp, smul_zero]

theorem invisible_iff (x : L) :
    x ∈ invisible A S ↔ ∀ p ∈ S, Tendsto (A.insert p x) tailFilter (𝓝 0) := by
  have hz (p : I) : observe A x p = 0 ↔ Tendsto (A.insert p x) tailFilter (𝓝 0) := by
    change ((0 : Value), readArray (A.insert p x)) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, true_and]
    have h := germ_eq (f := A.insert p x) (g := 0)
    simpa only [map_zero, sub_zero] using h
  exact ⟨fun h p hp => (hz p).mp (h p hp), fun h p hp => (hz p).mpr (h p hp)⟩

theorem same_class (x y : L) :
    (invisible A S).mkQ x = (invisible A S).mkQ y ↔
    ∀ p ∈ S, observe A x p = observe A y p := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (∀ p ∈ S, observe A (x - y) p = 0) ↔ _
  simp only [map_sub, Pi.sub_apply, sub_eq_zero]

variable (J : Current L I)

/-- Two solutions may differ as raw labels. Their classes agree, even
after restricting to the probes of a single selection. -/
theorem unique_mod {x y z : L} (hy : observe A y = correct A J x)
    (hz : observe A z = correct A J x) :
    (invisible A S).mkQ y = (invisible A S).mkQ z :=
  (same_class A S _ _).mpr fun p _ => congrFun (hy.trans hz.symm) p

/-- Descent of the input is a separate question. The precise extra
condition is that the corrected flux vanish on null inputs. -/
theorem descent_iff {d : Module.End ℂ L} (fit : ∀ V, observe A (d V) = correct A J V) :
    invisible A S ≤ (invisible A S).comap d ↔
    ∀ x ∈ invisible A S, ∀ p ∈ S, correct A J x p = 0 := by
  constructor
  · intro h x hx p hp
    rw [← fit]
    exact (show d x ∈ invisible A S from h hx) p hp
  · intro h x hx
    change ∀ p ∈ S, observe A (d x) p = 0
    rw [fit]
    exact h x hx

/-- Whenever descent holds, the representative defines one linear map
of the quotient. The statement includes its filtered degree. -/
theorem on_classes {d : Module.End ℂ L} (fit : ∀ V, observe A (d V) = correct A J V)
    (zero : ∀ x ∈ invisible A S, ∀ p ∈ S, correct A J x p = 0)
    (D : ℕ → Submodule ℂ L) (shift : ∀ k, ∀ x ∈ D k, d x ∈ D (k + 1)) :
    ∃ q : Module.End ℂ (L ⧸ invisible A S),
      (∀ x y, observe A y = correct A J x → q ((invisible A S).mkQ x) = (invisible A S).mkQ y) ∧
      ∀ k, ∀ v ∈ (D k).map (invisible A S).mkQ, q v ∈ (D (k + 1)).map (invisible A S).mkQ := by
  let N := invisible A S
  let q := N.mapQ N d ((descent_iff A S J fit).mpr zero)
  have eq (x : L) : q (N.mkQ x) = N.mkQ (d x) := rfl
  refine ⟨q, fun x y hy => (eq x).trans (unique_mod A S J (fit x) hy), ?_⟩
  rintro k _ ⟨x, hx, rfl⟩
  exact ⟨d x, shift k x hx, (eq x).symm⟩

end WardInterpolation
end
