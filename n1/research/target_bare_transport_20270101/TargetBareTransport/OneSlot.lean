import TargetBareTransport.Physical
import TargetBareTransport.Defect

/-! A single marked discrepancy, with arbitrary fixed mixed spectators on the same lattice. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

def marked (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare)
    (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Prop :=
  ∀ (m : ℕ) (a : Field → ℂ) (u v : Word Input) (f : Test),
    Separate (p m) (u ++ ((a,-ref a),f) :: v) →
    Tendsto (fun n => physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
      (u ++ ((a,-ref a),f) :: v)) atTop (𝓝 0)

theorem section_exists (h : IsBare X mix ι) :
    ∃ g : X.R → Input, ∀ r, evaluate X ι (g r) = r :=
  (covers h).hasRightInverse

theorem cancel {V W : Type} (f : V → W) (g : W → V) (e : ∀ w, f (g w) = w)
    (u : Word W) : words f (words g u) = u := by
  simp [words,List.map_map,Function.comp_def,e]

theorem marked_word (u v : Word Input) (a : Field → ℂ) (f : Test) :
    words (evaluate X ι) (u ++ ((a,-ref a),f) :: v) =
      words (evaluate X ι) u ++ (X.b a - ι (ref a),f) :: words (evaluate X ι) v := by
  simp [words,evaluate,sub_eq_add_neg]

theorem marked_iff (h : IsBare X mix ι) :
    marked p N c β Z mix ref ↔ slotTest X ι c β ref := by
  obtain ⟨g,e⟩ := section_exists h
  constructor
  · intro t m a u v f hw
    have E : words (evaluate X ι) (words g u ++ ((a,-ref a),f) :: words g v) =
        u ++ (X.b a - ι (ref a),f) :: v := by
      rw [marked_word,cancel _ g e,cancel _ g e]
    have d := t m a (words g u) (words g v) f ((separate (evaluate X ι)).mp (E.symm ▸ hw))
    simp only [← physical_eq h c β m,E] at d
    exact d
  · intro t m a u v f hw
    have d := (separate (evaluate X ι)).mpr hw
    rw [marked_word] at d
    simp only [← physical_eq h c β m,marked_word]
    exact t m a _ _ f d

end
end TargetBareTransport

#print axioms TargetBareTransport.marked
#print axioms TargetBareTransport.section_exists
#print axioms TargetBareTransport.cancel
#print axioms TargetBareTransport.marked_word
#print axioms TargetBareTransport.marked_iff
