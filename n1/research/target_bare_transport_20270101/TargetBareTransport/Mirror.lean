import TargetBareTransport.Value
import TargetBareTransport.Symmetry

/-! The single auxiliary observable for each whole word works without altering the cutoff or the order of its letters. -/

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

open scoped ComplexConjugate

theorem pairs (h : IsBare X mix ι) (k : IsBare Y mix κ) (w w' : Word Y.R)
    (hw : List.Forall₂ (fun e e' => e'.1 = Y.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) w w') :
    List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      (words (relabel k h) w) (words (relabel k h) w') := by
  induction hw with
  | nil => exact .nil
  | cons a _ ih =>
    exact .cons ⟨by dsimp only; rw [a.1,reflected],a.2⟩ ih

def comparison (h : IsBare X mix ι) (k : IsBare Y mix κ) {m : ℕ}
    (P : X.WordComparison c β m) : Y.WordComparison c β m where
  β' := P.β'
  u := P.u
  M := P.M
  W t n w := P.W t n (words (relabel k h) w)
  close := by
    intro ℓ w w' hw hm ε e
    have q := P.close ℓ (fun i => words (relabel k h) (w i))
      (fun i => words (relabel k h) (w' i))
      (fun i => ⟨(separate _).mpr (hw i).1,(half _).mpr (hw i).2⟩)
      (fun i => by
        have a := pairs h k _ _ (hm i)
        simpa only [words,List.map_reverse] using a)
      ε e
    simpa only [← append,value] using q

end
end TargetBareTransport

#print axioms TargetBareTransport.pairs
#print axioms TargetBareTransport.comparison
