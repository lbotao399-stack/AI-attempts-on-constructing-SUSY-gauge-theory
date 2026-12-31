import ChargeLimit.PauliTest
import ChargeLimit.Momentum

/-! Positivity of the mixed, opposite-chirality anticommutator
in scalar word readings. The weights are the very same coefficients
used in the translation relation on the physical domain. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux

abbrev Spinor := Fin 2 → ℂ
abbrev Block := Fin 2 → Fin 2 → ℂ

def test (u : Spinor) (A : Block) :=
  ∑ i, ∑ j, star (u i) * u j * A i j

def target (p : Fin 4 → ℝ) : Block :=
  fun i j => Spectral.weight (mixedWeight i j) p

lemma target_test (p : Fin 4 → ℝ) (u : Spinor) :
    test u (target p) = 2 * Spectral.weight (spin u) p := by
  unfold test target Spectral.weight mixedWeight spin
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def vector (u : Spinor) (x : Fin 2 → D) : D := ∑ i, u i • x i

def square (B : Entries D) (x y : Fin 2 → D) : Block :=
  fun i j => B (y i) (y j) + B (x j) (x i)

lemma diagonal (B : Entries D) (u : Spinor) (x : Fin 2 → D) :
    B (vector u x) (vector u x) = ∑ i, ∑ j, star (u i) * u j * B (x i) (x j) := by
  simp only [vector,Fin.sum_univ_two,map_add,map_smulₛₗ,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,starRingEnd_apply,RingHom.id_apply]
  ring

lemma test_square (B : Entries D) (u : Spinor) (x y : Fin 2 → D) :
    test u (square B x y) =
    B (vector u y) (vector u y) + B (vector (star u) x) (vector (star u) x) := by
  rw [diagonal,diagonal]
  simp only [test,square,Fin.sum_univ_two,Pi.star_apply,star_star]
  ring

lemma positive (w : ShiftLaw G S) (hg : Gram G) (ht : 0 < t) (u : Spinor)
    (x y : Fin 2 → D) : 0 ≤ (test u (square (w.translated ht 0) x y)).re := by
  have hb (v : D) : 0 ≤ (w.translated ht 0 v v).re := by
    have he := hg.positive (S (t/2) 0 v)
    rw [w.collapse (half_pos ht),add_halves] at he
    rwa [w.translated_apply]
  rw [test_square,add_re]
  exact add_nonneg (hb _) (hb _)

end Flux
end ChargeLimit.Heat
