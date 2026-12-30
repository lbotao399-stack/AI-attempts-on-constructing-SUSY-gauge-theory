import LatticeDag.Compact
import Mathlib.LinearAlgebra.Lagrange

/-! Real samples of a uniformly finite polynomial family. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial
variable {Ω : Type*} {f g : ℝ → Ω → ℂ}

def family (f : ℝ → Ω → ℂ) : Prop :=
  ∃ d : ℕ, ∀ x, ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ t : ℝ, p.eval (t:ℂ) = f t x

theorem family_const (c : Ω → ℂ) : family fun _ => c := by
  refine ⟨0, fun x => ⟨C (c x), ?_, ?_⟩⟩ <;> simp

theorem family_coord : family fun (t : ℝ) (_ : Ω) => (t : ℂ) := by
  refine ⟨1, fun _ => ⟨X, ?_, ?_⟩⟩ <;> simp

theorem family_add (hf : family f) (hg : family g) :
    family fun t x => f t x + g t x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b, fun x => ?_⟩
  obtain ⟨p,hp,ep⟩ := ha x
  obtain ⟨q,hq,eq⟩ := hb x
  exact ⟨p+q, (natDegree_add_le p q).trans (max_le_max hp hq),
    fun t => by rw [eval_add, ep, eq]⟩

theorem family_mul (hf : family f) (hg : family g) :
    family fun t x => f t x * g t x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, fun x => ?_⟩
  obtain ⟨p,hp,ep⟩ := ha x
  obtain ⟨q,hq,eq⟩ := hb x
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by rw [eval_mul, ep, eq]⟩

theorem family_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → Ω → ℂ}
    (h : ∀ i ∈ s, family (F i)) : family fun t x => ∑ i ∈ s, F i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using family_const (fun _ : Ω => 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact family_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem family_prod {ι : Type*} (s : Finset ι) {F : ι → ℝ → Ω → ℂ}
    (h : ∀ i ∈ s, family (F i)) : family fun t x => ∏ i ∈ s, F i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using family_const (fun _ : Ω => 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact family_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem family_uniform (p : ℂ[X]) : family fun (t : ℝ) (_ : Ω) => p.eval (t:ℂ) :=
  ⟨p.natDegree, fun _ => ⟨p, le_rfl, fun _ => rfl⟩⟩

#print axioms OrderedMass.family
#print axioms OrderedMass.family_const
#print axioms OrderedMass.family_coord
#print axioms OrderedMass.family_add
#print axioms OrderedMass.family_mul
#print axioms OrderedMass.family_sum
#print axioms OrderedMass.family_prod
#print axioms OrderedMass.family_uniform

end OrderedMass
end
