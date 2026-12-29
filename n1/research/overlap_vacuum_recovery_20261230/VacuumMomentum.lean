import StressClaim

/-!
# Translations and vacuum annihilation from the diagonal anticommutator
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

theorem momentum_zero (T : Theory) (ht : ∀ x, T.U.trans x T.Ω = T.Ω) (μ : Fin 4) :
    T.U.P μ T.Ω = 0 := by
  have z (v : E4) : T.U.gen v T.Ω = 0 := by
    apply Subtype.ext
    change fderiv ℝ (fun x => T.U.trans x T.Ω) 0 v = (0 : T.H)
    rw [show (fun x => T.U.trans x T.Ω) = (fun _ => (T.Ω : T.H)) from funext ht]
    simp
  rw [PoincareRep.P, LinearMap.smul_apply, z, smul_zero]

theorem diagonal_zero (s : LocalStress.Seed T) (ht : ∀ x, T.U.trans x T.Ω = T.Ω) (a : Fin 2) :
    T.Q a (T.Qb a T.Ω) + T.Qb a (T.Q a T.Ω) = 0 := by
  change (T.Q a * T.Qb a + T.Qb a * T.Q a) T.Ω = 0
  rw [s.charge_mixed]
  simp [LinearMap.sum_apply, momentum_zero T ht]

#print axioms VacuumBalance.momentum_zero
#print axioms VacuumBalance.diagonal_zero
end VacuumBalance
