import UniformConclusionProof
import Analytic

/-!
# The two applications on the smooth local domain of a theory

The additional inputs refer to the test functions and single currents.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {m n : I → ℕ} {v : T.U.smooth}

theorem profile_pairs (h : SYM T) (d : ProfileData T p R g) (α β : Fin 2)
    (left : Tendsto m f atTop) (right : Tendsto n f atTop)
    (apart : ∀ᶠ i in f, m i ≠ n i) (hv : v ∈ T.localVectors) (k : ℕ) :
    Tendsto (fun i => (graph T).p k
      (anti T g (false,α) (false,β) (m i) (n i) v)) f (nhds 0) ∧
    Tendsto (fun i => (graph T).p k
      (anti T g (true,α) (true,β) (m i) (n i) v)) f (nhds 0) ∧
    Tendsto (fun i => (graph T).p k
      (anti T g (false,α) (true,β) (m i) (n i) v -
        (-(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ) v)) f (nhds 0) :=
  pairs (data_inputs h d) (algebra_of_sym h) α β left right apart hv k

variable {κ : Type} [DecidableEq κ] {S : Finset κ}
  {σ : I → κ → ℕ} {w : List κ} {F : κ → Module.End ℂ T.U.smooth}

theorem profile_limit (h : SYM T) (d : ProfileData T p R g) (nd : w.Nodup) (ne : S.Nonempty)
    (q : κ → Row) (hf : ∀ j ∈ w, j ∉ S → F j ∈ fieldWords T)
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ))
    (grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop)
    {v} (hv : v ∈ T.localVectors) (k : ℕ) :
    Tendsto (fun i => ‖(T.U.energy k
        (word (T := T) S w (fun j => localized T g (q j) (σ i j)) F v -
          word (T := T) S w (fun j => charge T (q j)) F v) : T.H)‖)
      f (nhds 0) :=
  core_limit (F := F) (data_inputs h d) nd ne q
    (fun j hj hS => in_span (hf j hj hS)) diff grow hv k

#print axioms LocalCharge.profile_pairs
#print axioms LocalCharge.profile_limit
end LocalCharge
