import TurnCharge
import AxialParity

/-!
# Recover the parity of each of the two currents without assuming it
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem odd_delta (s : Seed T) (α : Fin 2) (V : T.L) :
    T.par (T.δ α V) = -T.δ α (T.par V) :=
  odd_variation s _ _ (turn_Q s α) (fun U g => (s.variation α U g).1) V

theorem odd_bar (s : Seed T) (α : Fin 2) (V : T.L) :
    T.par (T.δb α V) = -T.δb α (T.par V) :=
  odd_variation s _ _ (turn_Qb s α) (fun U g => (s.variation α U g).2) V

theorem even_bi (s : Seed T) (a b : Fin 2) : T.par (T.bi T.R a b) = T.bi T.R a b := by
  simp only [Theory.bi,map_sum,map_smul,even_R s]

theorem axial_minus (s : Seed T) (b : Fin 2) : T.par (T.lamb b) = -T.lamb b := by
  rw [Theory.lamb, odd_bar s]
  exact congrArg (fun W => -T.δb b W) (s.φ_scalar _).2

theorem axial_plus (s : Seed T) (a : Fin 2) : T.par (T.lam a) = -T.lam a := by
  rw [Theory.lam, odd_delta s]
  exact congrArg (fun W => -T.δ a W) (s.φ_scalar _).1

theorem current_odd (s : Seed T) (α : Fin 2) (μ : Fin 4) :
    T.par (T.J μ α) = -T.J μ α := by
  have e : (fun ν => T.par (T.J ν α)) = (fun ν => -T.J ν α) := by
    apply from_bispinors
    intro a b
    have q : T.bi (fun ν => T.J ν α) a b =
        T.δ α (T.bi T.R a b) + (4 * T.r / 3 * eps α a) • T.lamb b := by
      rw [s.δR]; abel
    have z : T.par (T.bi (fun ν => T.J ν α) a b) = -T.bi (fun ν => T.J ν α) a b := by
      rw [q, map_add, map_smul, axial_minus s, odd_delta s, even_bi s, smul_neg]
      abel
    simpa only [Theory.bi,map_sum,map_smul,smul_neg,Finset.sum_neg_distrib] using z
  exact congrFun e μ

theorem mirror_odd (s : Seed T) (α : Fin 2) (μ : Fin 4) :
    T.par (T.Jb μ α) = -T.Jb μ α := by
  have e : (fun ν => T.par (T.Jb ν α)) = (fun ν => -T.Jb ν α) := by
    apply from_bispinors
    intro a b
    have q : T.bi (fun ν => T.Jb ν α) a b =
        (4 * T.rb / 3 * epsd α b) • T.lam a - T.δb α (T.bi T.R a b) := by
      rw [s.δbR]; abel
    have z : T.par (T.bi (fun ν => T.Jb ν α) a b) = -T.bi (fun ν => T.Jb ν α) a b := by
      rw [q, map_sub, map_smul, axial_plus s, odd_bar s, even_bi s, smul_neg]
      abel
    simpa only [Theory.bi,map_sum,map_smul,smul_neg,Finset.sum_neg_distrib] using z
  exact congrFun e μ

#print axioms LocalStress.odd_delta
#print axioms LocalStress.odd_bar
#print axioms LocalStress.even_bi
#print axioms LocalStress.axial_minus
#print axioms LocalStress.axial_plus
#print axioms LocalStress.current_odd
#print axioms LocalStress.mirror_odd
end LocalStress
