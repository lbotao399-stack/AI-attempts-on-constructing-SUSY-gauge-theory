import TargetThinVolume.SumLimit

/-! Use the whole reflected polynomial. Its raw ordering already includes the parity convention for the future side of the plane. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {σ : V → X.R}
  {o : Ops V} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {D : SumOf V}
def gram (X : RawArray p N Z) (σ : V → X.R) (D : SumOf V) : SumOf X.R :=
  (List.ofFn fun i : Fin D.length => List.ofFn fun j : Fin D.length =>
    (conj (D.get i).1 * (D.get j).1, rawPair X σ (D.get i).2 (D.get j).2)).flatten

omit [AddCommGroup V] [Module ℂ V] in
theorem value_gram (X : RawArray p N Z) (σ : V → X.R) (D : SumOf V) (S : Word X.R → ℂ) :
    applySum S (gram X σ D) = rawForm X σ S D := by
  simp only [applySum,gram,List.map_flatten,List.map_ofFn,Function.comp_def,List.sum_flatten,
    List.sum_ofFn,rawForm]

theorem gram_disjoined (r : ∀ v, π (σ v) = v)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (a : ∀ t ∈ D, future t.2) (t : ℂ × Word X.R) (ht : t ∈ gram X σ D) :
    Disjoined t.2 := by
  simp only [gram,List.mem_flatten,List.mem_ofFn] at ht
  obtain ⟨R,⟨i,rfl⟩,e⟩ := ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp e
  exact pair_disjoint r st (a _ (D.get_mem i)) (a _ (D.get_mem j))

end
end TargetThinVolume

#print axioms TargetThinVolume.gram
#print axioms TargetThinVolume.value_gram
#print axioms TargetThinVolume.gram_disjoined
