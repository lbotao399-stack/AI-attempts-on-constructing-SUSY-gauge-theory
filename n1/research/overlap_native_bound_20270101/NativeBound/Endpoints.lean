import NativeBound.Fitted
import NativeBound.Point

/-! The subpower envelope depends on the fixed slot and physical word, and covers all active periods simultaneously. -/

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
variable {A : Design tr}

theorem InputsAt.ends (a : InputsAt A d) {v : Label} (p : WeightTurn.PureWeight d v)
    (l : List Factor) (k : ℕ) {D : ℝ} (b : 0 ≤ D) :
    Control tr (E := A.live d) fun i N u =>
      profilePrice (A.run d i N u).weighted v l k D := by
  have w : Control tr (E := A.live d) (fun _ N _ => (A.w.b N : ℝ) ^ (2*k)) :=
    ⟨_,a.width.power _,fun _ _ _ => le_rfl⟩
  have x := w.mul (a.end_cost l) (fun _ _ _ => Finset.sum_nonneg fun _ _ => unit_nonneg _ _ _)
  let M := ‖(mesh tr (A.q d) ^ 4)⁻¹‖ * D
  have m : 0 ≤ M := mul_nonneg (norm_nonneg _) b
  have y := (Control.fixed tr m).mul (a.pure p) (fun _ _ _ => norm_nonneg _)
  exact x.mul y (fun _ _ _ => mul_nonneg m (norm_nonneg _))

theorem InputsAt.power (a : InputsAt A d) {v : Label} (p : WeightTurn.PureWeight d v)
    (γ : List (Fin 4)) (l : List Factor) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i N, A.live d i N →
      ‖coeffL l (A.rows d v i N γ)‖ ≤ C * tr.a N ^ canonical d γ.length (wordWeight l) ε := by
  obtain ⟨c,b,h⟩ := a.layers
  obtain ⟨D,g,z⟩ := uniform (w := A.w) (A.q d) d b (half_pos e)
  obtain ⟨f,y,u⟩ := a.ends p l γ.length g
  obtain ⟨C,t,s⟩ := absorb y (A.q d) d γ.length (wordWeight l) e
  refine ⟨C,t,fun i N r => ?_⟩
  rw [A.on r]
  have vN := tr.a_pos N
  have vq := tr.a_pos (A.q d)
  let H := A.run d i N r
  refine (charge_total (ε := ε) H.weighted v l γ
    (z N H.after H.upper (h i N r) _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (u i N r) (by positivity)).trans (s N)

end NativeBound

#print axioms NativeBound.InputsAt.ends
#print axioms NativeBound.InputsAt.power
