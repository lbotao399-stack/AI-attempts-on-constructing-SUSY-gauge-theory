import WordLayout
import OrderedEstimate
import UniformRadii

/-!
# The ordered-word estimate with the original uniform quantifiers

Each position appears once. Arbitrary equal labels in distinct positions
are allowed. There is one constant and one threshold for *all* separated
tuples of indices and every relative order.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}
variable {F : κ → Module.End ℂ T.U.smooth}

theorem uniform_word (h : Inputs T p R g) (nd : w.Nodup) (ne : S.Nonempty)
    (q : κ → Row) (hf : ∀ j ∈ w, j ∉ S → Polynomial T (F j)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ s : κ → ℕ,
      Set.InjOn s (S : Set κ) → (∀ j ∈ S, N ≤ s j) →
      ‖(T.U.energy k
        (word (T := T) S w (fun j => localized T g (q j) (s j)) F T.Ω -
          word (T := T) S w (fun j => charge T (q j)) F T.Ω) : T.H)‖ ≤
        C * weight p (R (S.inf' ne s)) := by
  obtain ⟨C, hc, bound⟩ := ordered_bound h (word_layout q hf) nd ne
    (tuples_distinct ne) (tuples_grow ne) k
  obtain ⟨N, all⟩ := tuples_all ne bound
  refine ⟨C,hc,N,fun s diff move => ?_⟩
  have t := all s diff move
  rw [eval_moving (T := T), eval_global (T := T)] at t
  exact t

theorem word_limit (h : Inputs T p R g) (nd : w.Nodup) (ne : S.Nonempty)
    (q : κ → Row) (hf : ∀ j ∈ w, j ∉ S → Polynomial T (F j)) (k : ℕ) :
    Tendsto (fun s : κ → ℕ => ‖(T.U.energy k
      (word (T := T) S w (fun j => localized T g (q j) (s j)) F T.Ω -
        word (T := T) S w (fun j => charge T (q j)) F T.Ω) : T.H)‖)
      (tuples S ne) (nhds 0) := by
  have t := ordered_limit h (word_layout q hf) nd ne (tuples_distinct ne) (tuples_grow ne) k
  simp only [eval_moving (T := T),eval_global (T := T)] at t
  exact t

#print axioms LocalCharge.uniform_word
#print axioms LocalCharge.word_limit
end LocalCharge
