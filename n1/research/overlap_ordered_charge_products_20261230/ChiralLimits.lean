import PairAnti

/-!
# The three limiting anticommutators in the given spin frame
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {m n : I → ℕ} {v : T.U.smooth}

theorem pairs (h : Inputs T p R g) (a : Algebra T) (α β : Fin 2)
    (left : Tendsto m f atTop) (right : Tendsto n f atTop)
    (apart : ∀ᶠ i in f, m i ≠ n i) (hv : v ∈ T.localVectors) (k : ℕ) :
    Tendsto (fun i => (graph T).p k
      (anti T g (false,α) (false,β) (m i) (n i) v)) f (nhds 0) ∧
    Tendsto (fun i => (graph T).p k
      (anti T g (true,α) (true,β) (m i) (n i) v)) f (nhds 0) ∧
    Tendsto (fun i => (graph T).p k
      (anti T g (false,α) (true,β) (m i) (n i) v -
        (-(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ) v)) f (nhds 0) := by
  refine ⟨?_,?_,?_⟩
  · simpa [charge,a.undotted] using
      anti_limit h (false,α) (false,β) left right apart hv k
  · simpa [charge,a.dotted] using
      anti_limit h (true,α) (true,β) left right apart hv k
  · simpa only [charge,Bool.false_eq_true,if_false,if_true,a.mixed] using
      anti_limit h (false,α) (true,β) left right apart hv k

#print axioms LocalCharge.pairs
end LocalCharge
