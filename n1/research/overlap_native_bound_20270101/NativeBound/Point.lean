import NativeBound.Powers
import NativeBound.Terminal
import NativeBound.Chain
import NativeBound.Start

/-! A pointwise coefficient estimate after evaluating the actual fitted combination. Uniformity is proved separately. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable (H : History tr w d r q t N)

def vector (v : Label) : Rows LevelFlow.Field Unit d :=
  (mesh tr q ^ 4)⁻¹ • (path Unit H.after).symm (H.fit v)

def profilePrice (v : Label) (l : List Factor) (h : ℕ) (D : ℝ) :=
  (w.b N : ℝ) ^ (2*h) * costAt H.terminal l d *
    (‖(mesh tr q ^ 4)⁻¹‖ * D * ‖H.fit v‖)

theorem coefficient (v : Label) (l : List Factor) (γ : List (Fin 4)) :
    ‖coeffL l (H.native v γ)‖ ≤ (w.b N : ℝ) ^ (2*γ.length) *
      tr.a N ^ ((γ.length:ℝ) + (wordWeight l:ℝ)/2) *
      (costAt H.terminal l d * ‖vector H v‖) := by
  rw [H.value,word_price]
  have a := tr.a_pos N
  exact mul_le_mul_of_nonneg_left (word_bound _ _ _ _) (by positivity)

theorem charge_total (v : Label) (l : List Factor) (γ : List (Fin 4)) {D ε : ℝ}
    (e : ‖(path Unit H.after).symm (H.fit v)‖ ≤
      D * (tr.a q / tr.a N) ^ ((d:ℝ)/2 + ε/2) * ‖H.fit v‖) :
    ‖coeffL l (H.native v γ)‖ ≤ profilePrice H v l γ.length D *
      (tr.a N ^ ((γ.length:ℝ)+(wordWeight l:ℝ)/2) *
        (tr.a q/tr.a N) ^ ((d:ℝ)/2 + ε/2)) := by
  have a := tr.a_pos N
  have b : 0 ≤ costAt H.terminal l d := Finset.sum_nonneg fun _ _ => unit_nonneg _ _ _
  refine (coefficient H v l γ).trans ?_
  unfold vector profilePrice
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (norm_nonneg _)) b) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end NativeBound

#print axioms NativeBound.coefficient
#print axioms NativeBound.charge_total
