import RadiusSecond

/-!
# Uniform error target at the least available radius
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I κ : Type} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}
    {σ : I → κ → ℕ} {S : Finset κ}

def leastIndex (S : Finset κ) (ne : S.Nonempty) (σ : I → κ → ℕ) (i : I) :=
  S.inf' ne (σ i)

theorem least_le (ne : S.Nonempty) {j : κ} (hj : j ∈ S) (i : I) :
    leastIndex S ne σ i ≤ σ i j := Finset.inf'_le _ hj

theorem least_grows (ne : S.Nonempty)
    (grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop) :
    Tendsto (leastIndex S ne σ) f atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  have a : ∀ᶠ i in f, ∀ j ∈ S, k ≤ σ i j :=
    S.eventually_all.mpr fun j hj => (grow j hj).eventually (eventually_ge_atTop k)
  exact a.mono fun _ hi => Finset.le_inf' ne _ hi

theorem error_le (sc : Schedule p R) (ne : S.Nonempty)
    {j : κ} (hj : j ∈ S) (i : I) :
    weight p (R (σ i j)) ≤ weight p (R (leastIndex S ne σ i)) :=
  weight_anti sc.exponent (zero_lt_one.trans_le (sc.one _)) (sc.mono (least_le ne hj i))

#print axioms LocalCharge.leastIndex
#print axioms LocalCharge.least_le
#print axioms LocalCharge.least_grows
#print axioms LocalCharge.error_le
end LocalCharge
