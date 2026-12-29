import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
open Finset
namespace XuGap.NativeSchwartz
theorem originalU05CurrentFluxTrace851 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Fin 4 → E) (ht : LinearIndependent ℝ t)
    (a m r V : ℝ) (ha : a ≠ 0) (Θ : Fin 4 → Fin 4 → ℝ)
    (hflux : ∀ μ : Fin 4, (∑ ν : Fin 4, (a*Θ μ ν) • t ν) = (-r*m*V) • t μ) :
    (∀ μ ν : Fin 4, Θ μ ν = if μ=ν then r*(-m/a)*V else 0) ∧
      (∑ μ : Fin 4, Θ μ μ) = 4*r*(-m/a)*V := by
  classical
  have hh (μ ν : Fin 4) : a*Θ μ ν = if μ=ν then -r*m*V else 0 := by
    have heq : (∑ ν : Fin 4, (a*Θ μ ν) • t ν) =
      ∑ ν : Fin 4, (if μ=ν then -r*m*V else 0) • t ν := by
      rw [hflux μ]
      symm
      simp [ite_smul]
    have hzero : ∑ ν : Fin 4, (a*Θ μ ν - (if μ=ν then -r*m*V else 0)) • t ν = 0 := by
      simp_rw [sub_smul]
      rw [sum_sub_distrib,heq,sub_self]
    exact sub_eq_zero.mp ((linearIndependent_iff'.mp ht) univ
      (fun ν => a*Θ μ ν - (if μ=ν then -r*m*V else 0)) hzero ν (mem_univ _))
  have hh' (μ ν : Fin 4) : Θ μ ν = if μ=ν then r*(-m/a)*V else 0 := by
    have hx := hh μ ν
    by_cases h : μ=ν
    · simp [h] at hx ⊢
      field_simp
      nlinarith
    · simp [h,ha] at hx ⊢
      exact hx
  refine ⟨hh',?_⟩
  simp_rw [hh',ite_true]
  simp
  ring
#print axioms originalU05CurrentFluxTrace851
end XuGap.NativeSchwartz
