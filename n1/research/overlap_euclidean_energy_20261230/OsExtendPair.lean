import OsPush

/-!
# Extend a signed coefficient relation to all finite combinations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : (W →₀ ℂ) →ₗ[ℂ] H} {K : W → W → ℂ}

theorem extend_pair (a : ∀ u v, ⟪q u,q v⟫_ℂ = form K u v)
    (F G : W → W) (c : ℂ) (n : conj c * c = 1)
    (e : ∀ i j, K (G i) j = c * K i (F j)) (v u : W →₀ ℂ) :
    ⟪q v,q (push F u)⟫_ℂ = ⟪c • q (push G v),q u⟫_ℂ := by
  have y : form K (push G v) u = form (fun i j => K (G i) j) v u := by
    simpa only [push_id,id_eq] using moving K G id v u
  rw [inner_smul_left,a,a,moving_right,y]
  unfold form
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro i _
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro j _
  simp only [e]
  calc
    _ = (conj c * c) * (conj (v i) * (u j * K i (F j))) := by rw [n,one_mul]
    _ = _ := by ring

#print axioms OsReflection.extend_pair
end OsReflection
