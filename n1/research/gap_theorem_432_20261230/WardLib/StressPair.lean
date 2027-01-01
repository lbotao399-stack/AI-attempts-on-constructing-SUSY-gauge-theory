import WardLib.StressDefs

/-! Upstream's `fzStress`, built from the axial current of `SYM`, is the real-time stress tensor (port of `ward_gap/StressMatch.lean`). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT.StressMatch

open Theory StressPairs

variable {T : Theory}

set_option maxHeartbeats 1000000 in
theorem pair_eq (p n : ℂ) (hn : p * p * (n * n) * T.a = 2 * I) (c : ℝ) (x y : Slot) :
    (T.a : ℂ) • currentPair (Q T p n) (bar T p n) (deriv T p n) (J T c) x y =
      (-I * c) • ∑ α', ∑ α, ∑ β', ∑ β, (eps y.1 α' * eps y.2 α * eps x.1 β' * eps x.2 β) •
        comm T α α' β β' := by
  have k : (T.a : ℂ) * ((p * n) * (p * n)) = 2 * I := by rw [← hn]; ring
  have q0 : p * n ≠ 0 := by rintro e; simp [e] at k
  have ha : (T.a : ℂ) = 2 * I / ((p * n) * (p * n)) :=
    eq_div_of_mul_eq (mul_ne_zero q0 q0) k
  rw [ha]
  simp only [currentPair, Q, bar, deriv, J, comm, Fin.sum_univ_two, LinearMap.smul_apply,
    LinearMap.add_apply, Module.End.mul_apply, map_smul, map_add]
  generalize p * n = q at *
  match_scalars <;> field_simp <;> ring

end GoT.StressMatch
