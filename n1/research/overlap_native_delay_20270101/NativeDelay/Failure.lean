import NativeDelay.Powers
import NativeDelay.Symmetry
import NativeDelay.Limit

/-! Actual symmetric polynomial maps separate weightwise realization from a common-period match. This does not assert a failure of any physical correlator. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open Recon.Quarter

theorem drop (x : Label →ₗ[ℂ] Raw) (h : Lift x) (tr : Trajectory) (m : ℕ → ℕ)
    (i N : ℕ) :
    (bare tr h).ren i N (powerLabel (m i)) ≠
      (truncate (bare tr h) m).ren i N (powerLabel (m i)) := by
  intro k
  have t := DFunLike.congr_fun k []
  change (bare tr h).ren i N (powerLabel (m i)) [] =
    (bare tr h).ren i N (window (m i) (powerLabel (m i))) [] at t
  rw [missed,map_zero,bare_apply,if_pos rfl,Finsupp.zero_apply] at t
  apply power_nz (m i)
  apply Subtype.ext
  rw [← h.rep,t,map_zero]
  rfl

theorem truncate_implements (D : Renormalization tr) {m : ℕ → ℕ} (a : Tendsto m atTop atTop) :
    Implements (truncate D m) (fun _ _ _ => True) (fun _ => fam D) := by
  intro n
  filter_upwards [a.eventually (eventually_ge_atTop n)] with i e
  refine Eventually.of_forall fun N _ v p => ?_
  exact congrArg (D.ren i N) (window_fixes (dim_mono e p.mem))

theorem distinct (tr : Trajectory) (k : ℕ) :
    ∃ D D' : Renormalization tr, Covariant D ∧ Covariant D' ∧ Aligned D ∧ Aligned D' ∧
      (∀ i N v, v ∈ Label.dim k → D.ren i N v = D'.ren i N v) ∧
      Implements D' (fun _ _ _ => True) (fun _ => fam D) ∧ Alphabet D D' ∧ ¬ Common D D' := by
  obtain ⟨x,h⟩ := WeightTurn.exists_lift
  let m := fun i : ℕ => i + k
  have t : Tendsto m atTop atTop := tendsto_atTop_mono
    (show ∀ i, id i ≤ m i from fun i => Nat.le_add_right _ _) tendsto_id
  refine ⟨bare tr h,truncate (bare tr h) m,bare_covariant _ _,
    truncate_covariant _ (bare_covariant _ _),bare_aligned _ _,
    truncate_aligned _ (bare_aligned _ _),?_,truncate_implements _ t,alphabet_cut _ t,?_⟩
  · intro i N v p
    exact congrArg ((bare tr h).ren i N)
      (window_fixes (dim_mono (show k ≤ m i from Nat.le_add_left _ _) p)).symm
  · intro e
    obtain ⟨i,b⟩ := e.exists
    obtain ⟨N,t'⟩ := (b (powerLabel (m i))).exists
    exact drop x h tr m i N t'

end NativeDelay

#print axioms NativeDelay.drop
#print axioms NativeDelay.truncate_implements
#print axioms NativeDelay.distinct
