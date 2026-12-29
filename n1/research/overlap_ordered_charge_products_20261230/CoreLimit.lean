import CoreBound

/-!
# Convergence on the original local domain for any cofinal tuple filter
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}
variable {F : κ → Module.End ℂ T.U.smooth}

theorem core_limit (h : Inputs T p R g) (nd : w.Nodup) (ne : S.Nonempty)
    (q : κ → Row) (hf : ∀ j ∈ w, j ∉ S → Polynomial T (F j))
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ))
    (grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop)
    {v} (hv : v ∈ T.localVectors) (k : ℕ) :
    Tendsto (fun i => ‖(T.U.energy k
        (word (T := T) S w (fun j => localized T g (q j) (σ i j)) F v -
          word (T := T) S w (fun j => charge T (q j)) F v) : T.H)‖)
      f (nhds 0) := by
  obtain ⟨C, _, N, b⟩ := core_bound h nd ne q hf hv k
  have limit := (vanish_weight h.schedule.exponent
    (h.schedule.grow.comp (least_grows ne grow))).const_mul C
  rw [mul_zero] at limit
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ limit
  have last : ∀ᶠ i in f, ∀ j ∈ S, N ≤ σ i j :=
    S.eventually_all.mpr fun j hj => (grow j hj).eventually (eventually_ge_atTop N)
  filter_upwards [diff,last] with i hi he
  exact b _ hi he

#print axioms LocalCharge.core_limit
end LocalCharge
