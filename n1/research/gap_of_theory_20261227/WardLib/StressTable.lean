import WardLib.StressComm
import WardLib.StressPair
/-! Upstream's `fzStress`, built from the axial current of `SYM`, is the real-time stress tensor (port of `ward_gap/StressMatch.lean`). -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT.StressMatch
open Theory StressPairs

variable {T : Theory}
theorem pair_body (LA : Stmt.LabelAlgebra) (h : Core T) (p n : ℂ)
    (hn : p * p * (n * n) * T.a = 2 * I) (c : ℝ) (x y : Slot) :
    currentPair (Q T p n) (bar T p n) (deriv T p n) (J T c) x y =
      (-I * c) • ∑ α', ∑ α, ∑ β', ∑ β, (eps y.1 α' * eps y.2 α * eps x.1 β' * eps x.2 β) •
        body T α α' β β' := by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  apply smul_right_injective _ a0
  simp only
  rw [pair_eq p n hn]
  have cb (α α' β β') : comm T α α' β β' = (T.a : ℂ) • body T α α' β β' := comm_eq LA h α α' β β'
  simp only [cb, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  module

/-- `eps i (1 - i)`. -/
def sg (i : Fin 2) : ℂ := if i = 0 then 1 else -1

theorem pair_val (LA : Stmt.LabelAlgebra) (h : Core T) (p n : ℂ)
    (hn : p * p * (n * n) * T.a = 2 * I) (c : ℝ) (x y : Slot) :
    currentPair (Q T p n) (bar T p n) (deriv T p n) (J T c) x y =
      (-I * c * (sg y.1 * sg y.2 * sg x.1 * sg x.2)) •
        body T (1 - y.2) (1 - y.1) (1 - x.2) (1 - x.1) := by
  rw [pair_body LA h p n hn, MulAction.mul_smul (-I * c : ℂ) (sg y.1 * sg y.2 * sg x.1 * sg x.2)]
  refine congrArg (fun z : T.L => (-I * c : ℂ) • z) ?_
  generalize body T = B
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp [eps, sg]

end GoT.StressMatch
