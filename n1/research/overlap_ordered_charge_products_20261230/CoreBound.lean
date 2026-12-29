import CoreExtension

/-!
# The same graph rate at every vector of the original local core
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}
variable {F : κ → Module.End ℂ T.U.smooth}

theorem core_bound (h : Inputs T p R g) (nd : w.Nodup) (ne : S.Nonempty)
    (q : κ → Row) (hf : ∀ j ∈ w, j ∉ S → Polynomial T (F j))
    {v} (hv : v ∈ T.localVectors) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ s : κ → ℕ,
      Set.InjOn s (S : Set κ) → (∀ j ∈ S, N ≤ s j) →
      ‖(T.U.energy k
        (word (T := T) S w (fun j => localized T g (q j) (s j)) F v -
          word (T := T) S w (fun j => charge T (q j)) F v) : T.H)‖ ≤
        C * weight p (R (S.inf' ne s)) := by
  obtain ⟨D, a, rfl⟩ := represent hv
  obtain ⟨C,hc,N,all⟩ := uniform_word h (core_nodup nd) (ne.image some)
    (extra (false,0) q) (core_polys a hf) k
  refine ⟨C,hc,N,fun s diff grow => ?_⟩
  have used : ∀ j ∈ S.image some, N ≤ extra 0 s j := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact grow x hx
  have bound := all _ (core_inj diff) used
  rw [word_extra (T := T), word_extra (T := T), Finset.inf'_image] at bound
  exact bound

#print axioms LocalCharge.core_bound
end LocalCharge
