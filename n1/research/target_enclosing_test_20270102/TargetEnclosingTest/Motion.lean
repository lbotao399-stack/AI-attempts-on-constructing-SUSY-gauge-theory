import TargetEnclosingTest.Price
import TargetEnclosingTest.Compare

/-! The plateau derivative and both insertions are evaluated on the same product at each translation. The new test never enters the differentiated curve. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def Laws (F : ℝ → ℂ) (s : ℝ) (A : Finset J) (x : J → E4) (a : I4)
    (r c L : ℝ) : Prop :=
  ∃ (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (R : I4 → Tst →ₗ[ℂ] ℂ) (o : ℂ),
    (∀ j k, Θ j k = Θ k j) ∧ Conserves Θ x r ∧
    (∀ g : Tst, HasCompactSupport g → Separates A x r g →
      HasDerivAt F (∑ j, ∑ k, Θ k j (direction a j • d k g)) s) ∧
    Panel Θ R o x (c*r) L

theorem speed {F : ℝ → ℂ} {s D B r c L : ℝ} {A : Finset J} {x : J → E4}
    {a : I4} (p : 0 < r) (m : ‖x‖ ≤ D*r) (h : Cross A x r)
    (q : Price J D c B) (v : 0 ≤ L) {M : ℕ}
    (k : Laws F s A x a r c (L/r^(5+M))) :
    ∃ z, HasDerivAt F z s ∧ ‖z‖ ≤ (B*L) / r^(M+1) := by
  obtain ⟨Θ,R,o,d,e,w,g⟩ := k
  refine ⟨_,enclosing Θ R p _ h o d e w,?_⟩
  rw [norm_neg]
  refine (q A x a r p m h Θ R o _ (by positivity) g).trans ?_
  rw [pow_add,pow_succ r M]
  exact le_of_eq (by field_simp)

theorem trajectory {x : J → E4} {g D : ℝ} {a : I4} {A : Finset J}
    (d : 1 ≤ D) (b : ∀ i j, dist (x i) (x j) ≤ D*g)
    (h : Split x g a A) {u : J} (j : u ∈ A) (s : ℝ) (l : 0 ≤ s) :
    Cross A (centers A x a u s) (g+s) ∧ ‖centers A x a u s‖ ≤ D*(g+s) :=
  ⟨widening h u s,(size b j l a).trans (by nlinarith)⟩

theorem cluster {F : ℝ → ℂ} {x : J → E4} {g D c B L : ℝ} {a : I4} {A : Finset J}
    {M : ℕ} (n : 0 < M) (p : 0 < g) (d : 1 ≤ D)
    (b : ∀ i j, dist (x i) (x j) ≤ D*g)
    (h : Split x g a A) {u : J} (j : u ∈ A)
    (q : Price J D c B) (f : 0 ≤ B) (v : 0 ≤ L)
    (l : ∀ s, 0 ≤ s → Laws F s A (centers A x a u s) a (g+s) c (L/(g+s)^(5+M)))
    {y : ℂ} (e : Tendsto F atTop (𝓝 y)) :
    ‖F 0 - y‖ ≤ B*L / M / g^M := by
  refine cluster_estimate n p (mul_nonneg f v) ?_ e
  intro s t
  obtain ⟨k,r⟩ := trajectory d b h j s t
  exact speed (by positivity) r k q v (l s t)

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Laws
#print axioms TargetEnclosingTest.speed
#print axioms TargetEnclosingTest.trajectory
#print axioms TargetEnclosingTest.cluster
