import NativeFlow.Fixed
import WeightTurn.Mirror

/-! Independent onsets in each doubled weight, with no unavailable maps on small lattices. -/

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

structure Design (tr : Trajectory) where
  w : Width
  r : ℕ → ℕ
  q : ℕ → ℕ
  K : ℕ → ℕ
  live : WeightTurn.Region
  run : ∀ d i N, live d i N → History tr w d (r d) (q d) (q d + 2 * K d) N

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable (A : Design tr)

open scoped Classical in
def Design.rows : WeightTurn.Columns := fun d =>
  { toFun := fun v i N => if e : A.live d i N then (A.run d i N e).weighted.native v else 0
    map_add' := by
      intro u v
      funext i N
      simp only [Pi.add_apply]
      split
      · exact map_add _ _ _
      · rw [zero_add]
    map_smul' := by
      intro c x
      funext i N
      simp only [Pi.smul_apply,RingHom.id_apply]
      split
      · exact map_smul _ _ _
      · rw [smul_zero] }

theorem Design.on (u : A.live d i N) (V : Label) :
    A.rows d V i N = (A.run d i N u).weighted.native V := by
  simp only [Design.rows,LinearMap.coe_mk,AddHom.coe_mk,dif_pos u]

theorem Design.timing (u : A.live d i N) :
    A.r d ≤ A.q d ∧ A.q d + 2 * A.K d ≤ N ∧
      (A.run d i N u).after.length = N - A.q d := by
  let H := A.run d i N u
  have b := H.lower.duration
  have f := H.upper.duration
  have h := H.ends
  change _ ∧ _ ∧ H.after.length = _
  omega

end NativeBound

#print axioms NativeBound.Design.on
#print axioms NativeBound.Design.timing
