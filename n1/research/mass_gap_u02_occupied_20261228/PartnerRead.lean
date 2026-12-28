import XuGap.PartnerOrientation
import XuGap.PartnerBra

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Complete partner evaluation, with unrestricted spectator rows
-/

variable {n k : ℕ}

theorem blade_cons (u : Test (Slot n)) (f : Fin k → Test (Slot n)) :
    blade (Fin.cons u f) = gen u * blade f := by
  rw [blade,ExteriorAlgebra.ιMulti_succ_apply,Fin.cons_zero]
  have h : Matrix.vecTail (Fin.cons u f : Fin (k+1) → Test (Slot n)) = f := by
    funext i
    simp [Matrix.vecTail]
  rw [h]
  rfl

theorem partner_cons (u : Test (Slot n)) (f : Fin k → Test (Slot n)) :
    partner ∘ (Fin.cons u f : Fin (k+1) → Test (Slot n)) =
      Fin.cons (partner u) (partner ∘ f) := by
  funext i
  cases i using Fin.cases <;> simp

variable [NeZero n] {β : ℝ} {U : Config n} {a b : Bra (Slot n)}

theorem Mates.read_more (h : Mates a b) (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (f : Fin k → Test (Slot n)) :
    original U (b * blade (partner ∘ f)) = conj (original U (a * blade f)) := by
  induction h generalizing k with
  | unit =>
    rw [one_mul,one_mul,conjugate_blade U e ha]
  | add _ _ h t =>
    simp only [add_mul,map_add,h f,t f]
  | smul c _ h =>
    rw [Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,map_mul (starRingEnd ℂ),h f]
  | append u _ h =>
    have t := h (Fin.cons u f)
    rw [partner_cons,blade_cons,blade_cons,← mul_assoc,← mul_assoc] at t
    exact t

theorem Mates.evaluate (h : Mates a b) (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    original U b = conj (original U a) := by
  simpa only [blade_nil,mul_one] using h.read_more e ha (k := 0) (fun i => i.elim0)

#print axioms XuGap.OriginalMeasure.Occupied.blade_cons
#print axioms XuGap.OriginalMeasure.Occupied.partner_cons
#print axioms XuGap.OriginalMeasure.Occupied.Mates.read_more
#print axioms XuGap.OriginalMeasure.Occupied.Mates.evaluate

end XuGap.OriginalMeasure.Occupied
