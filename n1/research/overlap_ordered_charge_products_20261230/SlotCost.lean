import RadiusMin

/-!
# Pay for every other slot with the last gap of the schedule
-/
noncomputable section
open Filter
open scoped Filter
namespace LocalCharge
variable {I κ : Type} {f : Filter I} {p : ℝ} {R : ℕ → ℝ} {s S : Finset κ}
    {σ : I → κ → ℕ} {j y : κ}

def target (p : ℝ) (R : ℕ → ℝ) (S : Finset κ) (ne : S.Nonempty)
    (σ : I → κ → ℕ) (i : I) := weight p (R (leastIndex S ne σ i))

theorem pay (h : Schedule p R) (ne : S.Nonempty) (sub : s ⊆ S)
    (hy : y ∈ s) (diff : y ≠ j) (move : Tendsto (fun i => σ i j) f atTop) (m : ℕ) :
    ∀ᶠ i in f ⊓ 𝓟 (wins σ s j),
      scale p (previous R (σ i j)) ^ m * weight p (R (σ i j)) ≤ target p R S ne σ i := by
  filter_upwards [(prev_absorb h move m).filter_mono inf_le_left,
    smaller (σ := σ) (f := f) h hy diff] with i hi le
  exact hi.trans ((weight_anti h.exponent (zero_lt_one.trans_le (h.one _)) le).trans
    (error_le h ne (sub hy) i))

#print axioms LocalCharge.target
#print axioms LocalCharge.pay
end LocalCharge
