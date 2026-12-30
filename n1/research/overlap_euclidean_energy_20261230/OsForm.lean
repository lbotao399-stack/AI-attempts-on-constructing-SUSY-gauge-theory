import OsSpaceClaim

/-!
# The sesquilinear form on the free span
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W : Type} (K : W → W → ℂ)

theorem on_atoms (a b : W) : form K (atom a) (atom b) = K a b := by
  unfold form atom
  rw [Finsupp.sum_single_index,Finsupp.sum_single_index]
  · rw [map_one,one_mul,one_mul]
  · simp
  · simp

theorem add_left (u v w : W →₀ ℂ) :
    form K (u+v) w = form K u w + form K v w := by
  apply Finsupp.sum_add_index'
  · simp
  · intro i a b
    simp only [map_add,add_mul,Finsupp.sum_add]

theorem add_right (u v w : W →₀ ℂ) :
    form K u (v+w) = form K u v + form K u w := by
  unfold form
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro i _
  apply Finsupp.sum_add_index'
  · simp
  · intro j a b
    simp only [add_mul,mul_add]

theorem smul_left (u v : W →₀ ℂ) (c : ℂ) :
    form K (c • u) v = conj c * form K u v := by
  unfold form
  rw [Finsupp.sum_smul_index]
  · simp only [map_mul,mul_assoc,Finsupp.mul_sum]
  · simp

theorem smul_right (u v : W →₀ ℂ) (c : ℂ) :
    form K u (c • v) = c * form K u v := by
  unfold form
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro i _
  rw [Finsupp.sum_smul_index]
  · simp only [Finsupp.mul_sum,mul_assoc,mul_left_comm (conj (u i)) c]
  · simp

theorem positive (s : Positive K) (u : W →₀ ℂ) :
    (form K u u).im = 0 ∧ 0 ≤ (form K u u).re := by
  let z : u.support → W := fun i => i.val
  have a : quadratic (fun i j => K (z i) (z j)) (fun i => u (z i)) = form K u u := by
    unfold quadratic form Finsupp.sum z
    rw [← Finset.sum_coe_sort u.support]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_coe_sort u.support (fun j => conj (u i.val) * (u j * K i.val j))
  rw [← a]
  exact s z _

#print axioms OsReflection.on_atoms
#print axioms OsReflection.add_left
#print axioms OsReflection.add_right
#print axioms OsReflection.smul_left
#print axioms OsReflection.smul_right
#print axioms OsReflection.positive
end OsReflection
