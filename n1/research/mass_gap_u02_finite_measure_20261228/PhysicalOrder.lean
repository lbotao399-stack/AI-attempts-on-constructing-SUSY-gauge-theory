import XuGap.PhysicalDomain
import XuGap.AlternatingRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The physical order, with external left sources and repeated labels
-/

attribute [local instance] slot_nonzero
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)

def reorderSource (σ : Equiv.Perm (Fin q.degree)) : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨q.degree,fun U => q.rows U ∘ σ⟩

theorem reorder_domain (h : InDomain r q) (σ : Equiv.Perm (Fin q.degree)) :
    InDomain r (reorderSource r q σ) := fun j => h (σ j)

theorem reordered_word (U : r.gaugeConfig) (σ : Equiv.Perm (Fin q.degree)) :
    fieldWord U masslessTuning q.degree (q.rows U ∘ σ) =
      orientation σ * fieldWord U masslessTuning q.degree (q.rows U) := by
  have h := permuted_word (orderedMatrix (majoranaMatrix U masslessTuning))
    (orderRows (q.rows U)) σ
  rw [Units.smul_def,zsmul_eq_mul] at h
  exact h

theorem reordered_density (U : r.gaugeConfig) (σ : Equiv.Perm (Fin q.degree)) :
    sourceDensity r (reorderSource r q σ) U = orientation σ * sourceDensity r q U := by
  simp only [sourceDensity,reorderSource,reordered_word]
  ring

theorem invalid_degree (U : r.gaugeConfig)
    (h : ¬ Even q.degree ∨ slotCount r.geometry.n < q.degree) :
    sourceDensity r q U = 0 := by
  have hz : slotCount r.geometry.n ≠ 0 := NeZero.ne _
  have he := slot_even r.geometry.n
  rw [Nat.even_iff] at he
  rw [Nat.even_iff] at h
  have a : ¬ (q.degree ≤ slotCount r.geometry.n ∧
      (slotCount r.geometry.n - q.degree)%2 = 0) := by omega
  simp [sourceDensity,fieldWord,orderedWord,hz,a]

theorem repeated_density (U : r.gaugeConfig) (i j : Fin q.degree) (e : i ≠ j)
    (same : q.rows U i = q.rows U j) : sourceDensity r q U = 0 := by
  have t : fieldWord U masslessTuning q.degree (q.rows U) = 0 :=
    repeated_word _ (orderRows (q.rows U)) i j (congrArg orderRow same) e
  simp [sourceDensity,t]

theorem left_normalization (U : r.gaugeConfig) :
    (gaugeDensity r.beta U:ℂ) *
        leftSourceCoefficient U masslessTuning q.degree (q.rows U) /
        XuGap.actualU1VacuumDenominator r =
      (-1:ℂ)^(q.degree*(q.degree-1)/2) * sourceDensity r q U := by
  rw [sourceDensity,leftSourceCoefficient]
  ring

#print axioms XuGap.OriginalMeasure.reorder_domain
#print axioms XuGap.OriginalMeasure.reordered_word
#print axioms XuGap.OriginalMeasure.reordered_density
#print axioms XuGap.OriginalMeasure.invalid_degree
#print axioms XuGap.OriginalMeasure.repeated_density
#print axioms XuGap.OriginalMeasure.left_normalization

end XuGap.OriginalMeasure
