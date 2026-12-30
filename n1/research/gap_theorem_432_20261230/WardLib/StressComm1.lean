import WardLib.StressComm0

/-! Upstream's `fzStress`, built from the axial current of `SYM`, is the real-time stress tensor (port of `ward_gap/StressMatch.lean`). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

namespace GoT.StressMatch

open Theory StressPairs

variable {T : Theory}

set_option maxHeartbeats 4000000 in
/-- `[δ̄, δ] R` in terms of `Θ` and first derivatives of `R`. -/
theorem comm_eq1 (LA : Stmt.LabelAlgebra) (h : Core T) (α α' β β' : Fin 2) (hα : α = 1) :
    comm T α α' β β' = (T.a : ℂ) • ((2 : ℂ) • ∑ μ, ∑ ν, (tm μ β β' * tm ν α α') •
        (T.Θ μ ν + (1 / 4 : ℂ) • T.C3 μ ν) + (4 / 3 * eps α β * epsd α' β') • ∑ μ, T.Θ μ μ) := by
  have r1 : T.r • T.Fb = -(T.a : ℂ) • (∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR) := by
    have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
    rw [h.trace_mirror, smul_smul]; congr 1; field_simp
  have r2 : T.rb • T.F = -(T.a : ℂ) • (∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR) := by
    have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
    rw [h.trace, smul_smul]; congr 1; field_simp
  have e1 : T.δb α' (T.δ α (T.bi T.R β β')) = T.bi (fun μ => T.δb α' (T.J μ α)) β β' -
      (2 / 3 * eps α β * epsd α' β') • (T.r • T.Fb) := by
    rw [h.δR, map_sub, map_smul, (lam_var LA h _ _).2]
    simp only [bi, map_sum, map_smul, smul_smul]; congr 2; ring
  have e2 : T.δ α (T.δb α' (T.bi T.R β β')) = -T.bi (fun μ => T.δ α (T.Jb μ α')) β β' +
      (2 / 3 * eps α β * epsd α' β') • (T.rb • T.F) := by
    rw [h.δbR, map_add, map_neg, map_smul, (lam_var LA h _ _).1]
    simp only [bi, map_sum, map_smul, smul_smul]; congr 2; ring
  rw [comm, e1, e2, r1, r2]
  simp only [bi, h.δbJ, h.δJb, Theory.C1, Fin.sum_univ_four]
  generalize T.C3 = C
  subst hα
  fin_cases β <;> fin_cases α' <;> fin_cases β' <;>
    simp [tm, pauli, eps, epsd] <;> match_scalars <;> (try ring_nf) <;> (try simp only [I_sq]) <;> (try ring_nf)

end GoT.StressMatch
