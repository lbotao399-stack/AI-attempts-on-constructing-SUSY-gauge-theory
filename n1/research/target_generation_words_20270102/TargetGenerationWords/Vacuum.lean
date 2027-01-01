import TargetGenerationWords.Future

/-! Adjoin the vacuum to a finite family before taking any approximation. The resulting estimate applies to any registered positive reflection. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {α : Type} {T : Word α → ℂ} {θ : Word α → Word α}
theorem with_unit (H : OS T θ) {n : ℕ} (w : Fin n → Word α) (c : Fin n → ℂ)
    (a b : ℂ) :
    form T θ (Fin.cons [] w) (Fin.cons a (fun i => b * c i)) =
      star a * a * 1 + star a * b * (∑ i, c i * T (w i)) +
        star b * a * (∑ i, conj (c i) * T (θ (w i))) +
        star b * b * form T θ w c := by
  simp only [form, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, H.1,
    List.nil_append,List.append_nil,H.2.1,map_mul,Complex.star_def]
  simp only [Finset.sum_add_distrib,Finset.mul_sum]
  rw [← add_assoc]
  congr 2
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · funext i
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem vacuum_bound (H : OS T θ) {n : ℕ} {w : Fin n → Word α}
    (hw : ∀ i, future (w i)) (c : Fin n → ℂ) :
    ‖∑ i, c i * T (w i)‖ ^ 2 ≤ ‖form T θ w c‖ := by
  have v : ∀ j, future ((Fin.cons [] w : Fin (n+1) → Word α) j) := by
    intro j
    cases j using Fin.cases with
    | zero => simp [future,Disjoined]
    | succ i => simpa using hw i
  have p := Periodic.WordN.schwarz (x := 1) (u := ∑ i, c i * T (w i))
    (v := ∑ i, conj (c i) * T (θ (w i))) (y := form T θ w c) fun a b => by
      have z := H.2.2 _ _ v (Fin.cons a (fun i => b * c i))
      rw [with_unit H] at z
      exact z
  simpa using p

end
end TargetGenerationWords

#print axioms TargetGenerationWords.with_unit
#print axioms TargetGenerationWords.vacuum_bound
