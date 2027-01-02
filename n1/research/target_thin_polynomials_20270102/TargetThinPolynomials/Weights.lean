import TargetThinPolynomials.Ordered
import TargetThinRows.Integration

/-! Expand a scalar-weighted slot inside the original expectation, leaving the two ordered spectators fixed. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetThinRows TargetThinVolume
variable {α ι : Type} [Fintype ι]
def combine (z : ι → ℂ) (F : ι → Observable N) : Observable N :=
  ∑ i, z i • F i

theorem tame_combine (z : ι → ℂ) {F : ι → Observable N} (h : ∀ i, Tame (F i)) :
    Tame (combine z F) :=
  tame_sum (fun i => constant_multiple _ (h i)) _

theorem expectation_combine (hc : IsCutoff c) (z : ι → ℂ)
    {F : ι → Observable N} {L R : Observable N} (hF : ∀ i, Tame (F i))
    (hL : Tame L) (hR : Tame R) :
    expectation β c (L * (combine z F * R)) =
      ∑ i, z i * expectation β c (L * F i * R) := by
  have e : L * (combine z F * R) = ∑ i, z i • (L * F i * R) := by
    rw [combine,Finset.sum_mul,Finset.mul_sum]
    simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]
  rw [e]
  change latticeIntegral β c _ / vacuum N β c = _
  rw [finite_integral (f := fun i => z i • (L * F i * R)) hc (fun i => constant_multiple (z i) ((hL.mul (hF i)).mul hR)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scale_raw,mul_div_assoc]
  rfl

def loadSlot (z : α → ι → ℂ) (F : α × ι → Observable N) (a : α) :=
  combine (z a) (fun i => F (a,i))

theorem tame_product {J : Type*} (P : J → Observable N) (w : List J)
    (h : ∀ a ∈ w, Tame (P a)) : Tame (w.map P).prod := by
  induction w with
  | nil => exact tame_const _
  | cons a w ih => exact (h a List.mem_cons_self).mul (ih (fun i hi => h i (.tail a hi)))

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.combine
#print axioms TargetThinPolynomials.tame_combine
#print axioms TargetThinPolynomials.expectation_combine
#print axioms TargetThinPolynomials.loadSlot
#print axioms TargetThinPolynomials.tame_product
