import NativeBound.Accumulate
import NativeBound.Inverse

/-! Local estimates along the ordered array. The same C may serve different periods and endpoints. -/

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

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {B C : ℕ → ℝ} {ε : ℝ} {R : List (Layer LevelFlow.Field d)}

def Checks (tr : Trajectory) (w : Width) (C : ℕ → ℝ) :
    ℕ → List (Layer LevelFlow.Field d) → Prop
  | _, [] => True
  | j, S :: T => 1 ≤ ratioAt tr j ∧ w.b j ≤ w.b (j+1) ∧ Local S (C j) ∧
      Checks tr w C (j+1) T

theorem inverse_cons (S : Layer LevelFlow.Field d) (T : List (Layer LevelFlow.Field d))
    (x : Rows LevelFlow.Field Unit d) :
    (path Unit (S :: T)).symm x = (path Unit T).symm ((S.matrix Unit).symm x) := by
  rw [path]
  rfl

theorem combine (a : Track tr w s N R) (h : Checks tr w C s R)
    (p : ∀ j, 1 ≤ B j) (b : ∀ j, 2 * C j * B (j+1) ≤ B j * ratioAt tr j ^ ε)
    (x : Rows LevelFlow.Field Unit d) :
    ‖(path Unit R).symm x‖ ≤ B s * (tr.a s / tr.a N) ^ ((d:ℝ)/2 + ε) * ‖x‖ := by
  induction a generalizing x with
  | stop s =>
    rw [div_self (tr.a_pos s).ne',Real.one_rpow,mul_one,path]
    exact le_mul_of_one_le_left (norm_nonneg x) (p s)
  | @next s N S R e z _ ih =>
    obtain ⟨l,m,f,t⟩ := (show _ ∧ _ ∧ _ ∧ _ from h)
    have r := (zero_le_one.trans (p (s+1)))
    have u := div_pos (tr.a_pos (s+1)) (tr.a_pos N)
    rw [inverse_cons]
    refine (ih t _).trans ?_
    refine (mul_le_mul_of_nonneg_left (f.cost e z l m x) (by positivity)).trans ?_
    exact charge_price (b s) (norm_nonneg x)

theorem uniform (q d : ℕ) (c : Slow tr (fun j => 2 * C j)) (u : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N (R : List (Layer LevelFlow.Field d)),
      Track tr w q N R → Checks tr w C q R → ∀ x : Rows LevelFlow.Field Unit d,
      ‖(path Unit R).symm x‖ ≤ D * (tr.a q / tr.a N) ^ ((d:ℝ)/2 + ε) * ‖x‖ := by
  obtain ⟨B,p,b⟩ := early c u
  exact ⟨B q,zero_le_one.trans (p q),fun _ _ a h => combine a h p b⟩

end NativeBound

#print axioms NativeBound.inverse_cons
#print axioms NativeBound.combine
#print axioms NativeBound.uniform
