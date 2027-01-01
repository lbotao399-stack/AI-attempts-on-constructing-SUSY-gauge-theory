import ChargeLimit.FermiTrace
import ChargeLimit.FermiStar

/-! Orthogonality of shifted waves, proved by translation across both seams. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

lemma modulus (cut k x : Lattice N) :
    star (wave cut (frequency k) x) * wave cut (frequency k) x = 1 := by
  have hu : ∀ i, star (frequency k i) * frequency k i = 1 := circle k
  simp only [wave,star_prod,star_pow,← Finset.prod_mul_distrib,← mul_pow,hu,
    one_pow,Finset.prod_const_one]

lemma translate_pair (cut k l x : Lattice N) (i : Fin 4) :
    star (wave cut (frequency k) (x+unitStep i)) * wave cut (frequency l) (x+unitStep i) =
      star (frequency k i) * frequency l i *
        (star (wave cut (frequency k) x) * wave cut (frequency l) x) := by
  rw [mul_mul_mul_comm,← star_mul,mul_comm (wave _ _ x) (frequency k i),← (anti k).step cut x i,← (anti l).step cut x i,star_mul]
  split <;> simp

def pairing (cut k l : Lattice N) : ℂ :=
  ∑ x, star (wave cut (frequency k) x) * wave cut (frequency l) x

lemma translates (cut k l : Lattice N) (i : Fin 4) :
    star (frequency k i) * frequency l i * pairing cut k l = pairing cut k l := by
  unfold pairing
  rw [Finset.mul_sum]
  simp only [← translate_pair]
  exact Equiv.sum_comp (Equiv.addRight (unitStep i : Lattice N))
    (fun x => star (wave cut (frequency k) x) * wave cut (frequency l) x)

theorem orthogonal (cut k l : Lattice N) :
    pairing cut k l = if k = l then (N.val:ℂ)^4 else 0 := by
  split
  · subst l
    simp only [pairing,modulus,Finset.sum_const,Finset.card_univ,TreeHaar.card_sites]
    simp
  by_contra hp
  apply ‹k ≠ l›
  apply frequency_injective N
  funext i
  have he : star (frequency k i) * frequency l i = 1 :=
    mul_right_cancel₀ hp (by rw [translates,one_mul])
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (circle k i)) ((circle k i).trans he.symm)

end ChargeLimit.Propagator
