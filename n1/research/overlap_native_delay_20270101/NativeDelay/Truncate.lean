import NativeDelay.Words
import WeightTurn.Projection

/-! Cutting the label expansion at any period-dependent weight gives an honest renormalization with one uniform constant. -/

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

theorem window_small (h : v ∈ Label.dim d) (m : ℕ) : window m v ∈ Label.dim d := by
  rw [← window_fixes h,nested]
  exact dim_mono (min_le_right _ _) (window_dim _ _)

theorem window_cap (h : v ∈ Label.dim d) (m : ℕ) : window (min m d) v = window m v := by
  rw [← nested,window_fixes h]

def truncate (D : Renormalization tr) (m : ℕ → ℕ) : Renormalization tr where
  ren i N := (D.ren i N).comp (window (m i))
  ren_dim i N n V h γ := D.ren_dim i N n _ (window_small h _) γ
  ren_bound n V h γ l ε p := by
    choose C k using fun j : Fin (n+1) =>
      D.ren_bound n _ (window_small h j.val) γ l ε p
    obtain ⟨b,_,u⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
    refine ⟨C b,fun i N => ?_⟩
    let j : Fin (n+1) := ⟨min (m i) n,Nat.lt_succ_of_le (min_le_right _ _)⟩
    rw [LinearMap.comp_apply,← window_cap h]
    exact (k j i N).trans (mul_le_mul_of_nonneg_right
      (u j (Finset.mem_univ _)) (Real.rpow_nonneg (tr.a_pos N).le _))

theorem alphabet_cut (D : Renormalization tr) {m : ℕ → ℕ} (p : Tendsto m atTop atTop) :
    Alphabet D (truncate D m) := by
  intro S
  have a (v : Label) : ∀ᶠ i in atTop, window (m i) v = v := by
    obtain ⟨n,h⟩ := exists_dim v
    filter_upwards [p.eventually (eventually_ge_atTop n)] with i k
    exact window_fixes (dim_mono k h)
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr fun v _ => a v] with i f
  exact Eventually.of_forall fun N v h => congrArg (D.ren i N) (f v h).symm

end NativeDelay

#print axioms NativeDelay.window_small
#print axioms NativeDelay.window_cap
#print axioms NativeDelay.alphabet_cut
