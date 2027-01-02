import RareIntegral.Marked

/-! The principal value needs the coefficient identity only on the open good domain. Complete guard lists control all used hard arguments and all free reads. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Guarded (Record remote picks branches edges fiber fresh)
open ProtectedIntegral (Plan Coefficient Form amplitude sample shield assemble bill)
open MovingIntegral (Input)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {J T Seed : Type} {s : Finset J} {d N : ℕ} {R t : ℝ}
    (p : Plan s (Fin d)) (blocked : Seed → Finset T) (rows : Fin d → Record T J)
    (a : Coefficient p) (U : Input s) (v z : J → Fin 3 → ℝ)

variable (full : Complete p rows) (hr : 0 < R)

include hr in
theorem tested (i : Fin d) (ne : interior R (guard (rows i) z) ≠ 0) :
    ∀ j ∈ (rows i).guards, FrozenLog.square (z j) < (16*R)^2 := by
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hj
  exact lt_of_not_ge fun e => ne (Finset.prod_eq_zero (Finset.mem_univ k) (inner_zero hr e))

include hr full in
theorem inputs (i : Fin d) (ne : interior R (guard (rows i) z) ≠ 0) :
    (∀ j ∈ p.uses i, FrozenLog.square (z j) < (16*R)^2) ∧
    (∀ j ∈ p.free i, FrozenLog.square (z j.val) < (16*R)^2) := by
  have e := tested rows z hr i ne
  exact ⟨fun j hj => e _ ((full i).1 _ hj),fun j hj => e _ ((full i).2 _ hj)⟩

include hr full in
theorem on_domain (ht : 0 < t) (i : Fin d) (E : ℂ)
    (good : (∀ j ∈ (rows i).guards, FrozenLog.square (z j) < (16*R)^2) →
      sample p a i U = E)
    (margin₀ : ∀ j ∈ p.uses i, FrozenLog.square (z j) < (16*R)^2 →
      FrozenLog.square (v j) ≤ (p.width i*t)^2) :
    principal R (sample p a i U) (shield p t i v) (guard (rows i) z) =
      ProtectedIntegral.apply .exponent E (interior R (guard (rows i) z)) := by
  by_cases e : interior R (guard (rows i) z) = 0
  · simp [principal,e,ProtectedIntegral.apply]
  have h := (inputs p rows z full hr i e).1
  have q : shield p t i v = 1 := Finset.prod_eq_one fun j hj =>
    ProtectedIntegral.plateau (p.positive i) ht (margin₀ j hj (h j hj))
  rw [principal,good (tested rows z hr i e),q,one_mul]

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.tested
#print axioms XuGap.RareIntegral.inputs
#print axioms XuGap.RareIntegral.on_domain
