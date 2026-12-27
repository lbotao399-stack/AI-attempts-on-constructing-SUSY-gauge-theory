import XuGap.HookCurrent
import XuGap.PointMultiplet

/-!
# Trace of the mixed variation in an arbitrary dotted polarization
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Both odd actions here include the phase of the descent equations. -/
structure HookFrame (V : Type*) [AddCommGroup V] [Module ℂ V] where
  Q : Fin 2 → Module.End ℂ V
  bar : Fin 2 → Module.End ℂ V
  d : Fin 2 → Fin 2 → Module.End ℂ V
  J : Fin 2 → Fin 2 → V
  X : V
  adj : ∀ i, Q 1 (J 0 i) - Q 0 (J 1 i) = bar i X
  mixed : ∀ b i v, bar i (Q b v) + Q b (bar i v) = (2:ℂ) • d b i v
  square : ∀ i k v, bar i (bar k v) + bar k (bar i v) = 0
  commute : ∀ b i k v, Q b (d i k v) = d i k (Q b v)
  partials : ∀ i j k l v, d i j (d k l v) = d k l (d i j v)

variable (F : HookFrame V)

def spinEval (z : WeylPair) (A : Fin 2 → V) : V := z 0 • A 0 + z 1 • A 1

def HookFrame.p (i : Fin 2) (z : WeylPair) := spinEval z (F.d i)
def HookFrame.j (i : Fin 2) (z : WeylPair) := spinEval z (F.J i)
def HookFrame.q (z : WeylPair) := spinEval z F.bar
def HookFrame.pair (b i : Fin 2) (z : WeylPair) := F.Q b (F.q z (F.j i z))

theorem HookFrame.q_square (z : WeylPair) (v : V) : F.q z (F.q z v) = 0 := by
  have e (i : Fin 2) : F.bar i (F.bar i v) = 0 := by
    have h := F.square i i v
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e]
  linear_combination (norm := module) (z 0 * z 1) • F.square 0 1 v

theorem HookFrame.polar_bracket (z : WeylPair) (b : Fin 2) (v : V) :
    F.q z (F.Q b v) + F.Q b (F.q z v) = (2:ℂ) • F.p b z v := by
  simp only [HookFrame.q,HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) z 0 • F.mixed b 0 v + z 1 • F.mixed b 1 v

theorem HookFrame.polar_trace (z : WeylPair) :
    F.pair 1 0 z - F.pair 0 1 z =
      (2:ℂ) • (F.p 1 z (F.j 0 z) - F.p 0 z (F.j 1 z)) := by
  have h : F.Q 1 (F.j 0 z) - F.Q 0 (F.j 1 z) = F.q z F.X := by
    simp only [HookFrame.j,HookFrame.q,spinEval,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply]
    linear_combination (norm := module) z 0 • F.adj 0 + z 1 • F.adj 1
  have r := congrArg (F.q z) h
  rw [map_sub,F.q_square] at r
  unfold HookFrame.pair
  linear_combination (norm := module)
    F.polar_bracket z 1 (F.j 0 z) - F.polar_bracket z 0 (F.j 1 z) - r

theorem HookFrame.polar_skew (z : WeylPair) (b i : Fin 2) :
    F.pair b i z - F.pair i b z =
      (2:ℂ) • (F.p b z (F.j i z) - F.p i z (F.j b z)) := by
  fin_cases b <;> fin_cases i <;> simp
  · linear_combination (norm := module) -F.polar_trace z
  · exact F.polar_trace z

#print axioms XuGap.HookFrame.q_square
#print axioms XuGap.HookFrame.polar_bracket
#print axioms XuGap.HookFrame.polar_trace
#print axioms XuGap.HookFrame.polar_skew

end XuGap
