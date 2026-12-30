import GradedCurrent

/-!
# The two-sided local operation and its linear dependence on a charge
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

def act (T : Theory) (V : T.L) (h : Test) :
    Module.End ℂ T.U.smooth →ₗ[ℂ] Module.End ℂ T.U.smooth where
  toFun A := A * T.field V h - T.field (T.par V) h * A
  map_add' A B := by simp only [add_mul,mul_add]; abel
  map_smul' c A := by simp only [smul_mul_assoc,mul_smul_comm, RingHom.id_apply,smul_sub]

def Local (T : Theory) (J : Fin 4 → T.L) : Prop :=
  ∀ {f h : Test}, Spacelike f h → ∀ V μ, act T V h (T.field (J μ) f) = 0

theorem first (s : Seed T) (a : Fin 2) : Local T (fun μ => T.J μ a) :=
  fun d V μ => graded_left s d V a μ

theorem second (s : Seed T) (a : Fin 2) : Local T (fun μ => T.Jb μ a) :=
  fun d V μ => graded_right s d V a μ

#print axioms WeakWard.act
#print axioms WeakWard.Local
#print axioms WeakWard.first
#print axioms WeakWard.second
end WeakWard
