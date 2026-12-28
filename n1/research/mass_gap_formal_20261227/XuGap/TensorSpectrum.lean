import XuGap.TransportCartan

/-!
# Algebraic projections on locally finite tensor representations

There is no uniform bound on the number of weights. Every individual
vector is a finite sum of eigenvectors.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {M : Module.End ℂ V} {a b c : ℂ} {x v w : V}

def TensorSpectrum (M : Module.End ℂ V) :=
  ∀ v : V, ∃ (n : ℕ) (l : Fin n → ℂ) (y : Fin n → V),
    v = ∑ i, y i ∧ ∀ i, M (y i) = l i • y i

def TensorPart (M : Module.End ℂ V) (a : ℂ) (v w : V) :=
  M w = a • w ∧ ∃ x : V, v = w + (M x - a • x)

theorem tensor_eigen_cancel {I : Type*} (s : Finset I) (l : I → ℂ)
    (y : I → V) (h : ∀ i ∈ s, M (y i) = l i • y i)
    (k : M v = a • v)
    (hv : v = ∑ i ∈ s, (l i - a) • y i) : v = 0 := by
  classical
  induction s using Finset.induction_on generalizing v y with
  | empty => simpa only [Finset.sum_empty] using hv
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hv
    have t (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    by_cases e : l i = a
    · rw [e,sub_self,zero_smul,zero_add] at hv
      exact ih y t k hv
    have eq : (a - l i) • v = ∑ j ∈ s, (l j - a) • ((l j - l i) • y j) := by
      rw [sub_smul,← k,hv,map_add,map_smul,h i (Finset.mem_insert_self _ _),
        smul_add,smul_comm (l i) (l i-a),add_sub_add_left_eq_sub,map_sum,
        Finset.smul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul,t j hj]
      module
    have he := ih (fun j => (l j-l i) • y j) (fun j hj => by
        rw [map_smul,t j hj,smul_comm])
      (by rw [map_smul,k,smul_comm]) eq
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm e))

theorem TensorSpectrum.disjoint (d : TensorSpectrum M) (h : M v = a • v)
    (hx : v = M x - a • x) : v = 0 := by
  obtain ⟨n,l,y,e,k⟩ := d x
  apply tensor_eigen_cancel Finset.univ l y (fun i _ => k i) h
  rw [hx,e,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  simp only [k,sub_smul]

#print axioms XuGap.tensor_eigen_cancel
#print axioms XuGap.TensorSpectrum.disjoint

end XuGap
