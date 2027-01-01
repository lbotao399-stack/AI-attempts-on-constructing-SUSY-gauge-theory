import TargetBareClover.Colour

/-! A local polynomial test for scalar matrix entries. Constants act through the same algebra map. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def polynomial (f : Links → ℂ) : Prop :=
  (fun U => algebraMap ℂ Gluinos (f U)) ∈ Bare

theorem constant (c : ℂ) : polynomial (fun _ => c) :=
  Bare.algebraMap_mem c

theorem times {f h : Links → ℂ} (hf : polynomial f) (hh : polynomial h) :
    polynomial (fun U => f U * h U) := by
  unfold polynomial
  simp only [map_mul]
  exact Bare.mul_mem hf hh

theorem total {α : Type} [Fintype α] {f : α → Links → ℂ} (h : ∀ i, polynomial (f i)) :
    polynomial (fun U => ∑ i, f i U) := by
  have hs := Bare.sum_mem (t := Finset.univ)
    (f := fun i U => algebraMap ℂ Gluinos (f i U)) (fun i _ => h i)
  unfold polynomial
  simp only [map_sum]
  convert hs using 1
  ext U
  simp only [Finset.sum_apply]

def coordinates (f : Links → SU2) : Prop :=
  ∀ a b, polynomial (fun U => (f U).val a b)

theorem product {f h : Links → SU2} (hf : coordinates f) (hh : coordinates h) :
    coordinates (fun U => f U * h U) := by
  intro a b
  change polynomial (fun U => ((f U).val * (h U).val) a b)
  simp only [Matrix.mul_apply]
  exact total (fun i => times (hf a i) (hh i b))

theorem observes {f : Links → SU2} (hf : coordinates f) (a : Fin 3) :
    polynomial (fun U => signal a (f U)) := by
  simp only [signal,div_eq_mul_inv,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact times (total fun i => total fun j => times (constant (pauli a i j)) (hf j i))
    (constant _)

end
end TargetBareClover

#print axioms TargetBareClover.polynomial
#print axioms TargetBareClover.constant
#print axioms TargetBareClover.times
#print axioms TargetBareClover.total
#print axioms TargetBareClover.coordinates
#print axioms TargetBareClover.product
#print axioms TargetBareClover.observes
