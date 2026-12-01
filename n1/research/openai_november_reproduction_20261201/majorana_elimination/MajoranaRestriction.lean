import YM.QCD.Grass.Schur

/- The November coefficient norm and blade orientation are used on both sides. -/
noncomputable section
open Finset
namespace YM.QCD.Grass

variable {A B : Type*} [Fintype A] [Fintype B]

private lemma product_bound {M : Type*} [NormedRing M] [NormOneClass M]
    (l : List M) {r : ℝ} (hr : 0 ≤ r) (h : ∀ v ∈ l, ‖v‖ ≤ r) :
    ‖l.prod‖ ≤ r ^ l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul (h v (by simp))
      (ih (fun u hu => h u (by simp [hu]))) (norm_nonneg _) hr)

lemma restriction_mono_bound (f : Alg A →ₐ[ℂ] Alg B) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖f (atom i)‖ ≤ r) (s : Finset A) : ‖f (mono s)‖ ≤ r ^ s.card := by
  obtain ⟨g, _, _, e⟩ := expression s
  rw [e, map_list_prod]
  have bound := product_bound ((List.ofFn (atom ∘ g)).map f) hr (by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact h (g i))
  simpa using bound

lemma restriction_degree_bound (f : Alg A →ₐ[ℂ] Alg B) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖f (atom i)‖ ≤ r) {q : ℕ} {x : Alg A} (hx : x ∈ layer A q) :
    ‖f x‖ ≤ r ^ q * ‖x‖ := by
  classical
  calc
    ‖f x‖ = ‖∑ s, coef s x • f (mono s)‖ := by
      conv_lhs => rw [← write x, map_sum]; simp only [map_smul]
    _ ≤ ∑ s, ‖coef s x • f (mono s)‖ := norm_sum_le ..
    _ ≤ ∑ s, ‖coef s x‖ * r ^ q := by
      apply sum_le_sum
      intro s _
      rw [norm_smul]
      by_cases hs : s.card = q
      · exact mul_le_mul_of_nonneg_left (hs ▸ restriction_mono_bound f hr h s) (norm_nonneg _)
      · simp [spectrum hx s hs]
    _ = r ^ q * ‖x‖ := by rw [← sum_mul, ← norm_def, mul_comm]

/-- Each Dirac coordinate restricts to one signed Majorana coordinate.
The two halves may map to the same generator. -/
def restrictCoordinates (label : A → B) (z : A → ℂ) : Alg A →ₐ[ℂ] Alg B :=
  exterior ((thetaBasis A).constr ℂ (fun i => z i • thetaBasis B (label i)))

lemma restrictCoordinates_atom (label : A → B) (z : A → ℂ) (i : A) :
    restrictCoordinates label z (atom i) = z i • atom (label i) := by
  rw [restrictCoordinates, atom, ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis,
    map_smul]
  rfl

lemma majorana_degree_bound (label : A → B) (z : A → ℂ)
    (hz : ∀ i, ‖z i‖ = 1 / Real.sqrt 2) {q : ℕ} {x : Alg A}
    (hx : x ∈ layer A q) :
    ‖restrictCoordinates label z x‖ ≤ (1 / Real.sqrt 2) ^ q * ‖x‖ := by
  apply restriction_degree_bound _ (by positivity) _ hx
  intro i
  rw [restrictCoordinates_atom, norm_smul, norm_atom, mul_one, hz]

end YM.QCD.Grass

#print axioms YM.QCD.Grass.majorana_degree_bound
