import TargetFree.Prices

/-! The exact two-point fragment of (9) needed here. The centred shift and the field coordinates may depend on the interior scale. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem of_nine (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {σ : ℂ} (hs : σ ≠ 0) {d : ℝ} (hd : 0 < d)
    (bound : ∀ F G : Tests,
      ∀ hf : ∀ i, ProfileAt d (front i) (F i), ∀ hg : ∀ j, ProfileAt d (back j) (G j),
      (∀ i j, Separated (F i) (G j)) →
      ∃ (x : ℕ → ℝ), Tendsto x atTop atTop ∧
      ∃ (z : ℕ → Space) (t : ℕ → ℝ) (ht : ∀ q, 0 < t q)
        (u : ℕ → Panel → Bare) (A : ℕ → Matrix Labels Labels ℂ)
        (a b : ℕ → Panel → ℂ), ∀ i j, ∃ C : ℝ, ∀ᶠ q in atTop,
        ‖subtracted W ι
          (smaller F (fun r => compact_of_profile (hf r)) (z q) (ht q))
          (smaller G (fun r => compact_of_profile (hg r)) (z q) (ht q))
          (u q) (change (columns ref spinPair) (A q)) (a q) (b q) i j - freeSheet σ F G i j‖ ≤
            C * price (x q)) :
    short p N c β mix φ ψ ref := by
  refine ⟨σ,hs,d,hd,?_⟩
  intro F G hf hg sep ε he
  obtain ⟨x,hx,z,t,ht,u,A,a,b,hpce⟩ := bound F G hf hg sep
  let hf' := fun i => compact_of_profile (hf i)
  let hg' := fun j => compact_of_profile (hg j)
  let D q := subtracted W ι (smaller F hf' (z q) (ht q)) (smaller G hg' (z q) (ht q))
    (u q) (change (columns ref spinPair) (A q)) (a q) (b q)
  obtain ⟨q,hq⟩ := (prices (D := D) (H := freeSheet σ F G) hx hpce (half_pos he)).exists
  exact ⟨z q,t q,ht q,u q,A q,seen_of_limit h hp hS hW
    (smaller_separated hf' hg' sep (z q) (ht q)) he hq⟩

end
end TargetFree

#print axioms TargetFree.of_nine
