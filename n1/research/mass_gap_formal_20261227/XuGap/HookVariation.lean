import XuGap.HookPair

/-!
# The mixed charge variation and the coefficient three halves
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : HookFrame V) (T : SpinStress V)

def stressEval (T : SpinStress V) (i b : Fin 2) (z : WeylPair) :=
  spinEval z (fun j => spinEval z (fun k => T (i,j) (b,k)))

/-- The symmetrized stress identity of Appendix D.1 with both charges
phased. The stress coefficient a is iκ on the first side and -iκ on
the conjugate side. -/
def HookFrame.StressIdentity (a : ℂ) : Prop :=
  ∀ b i z, F.pair b i z + F.pair i b z =
    (2*a) • stressEval T i b z + F.p b z (F.j i z) + F.p i z (F.j b z)

def HookFrame.currentCurl (z : WeylPair) :=
  F.p 0 z (F.q z (F.j 1 z)) - F.p 1 z (F.q z (F.j 0 z))

variable {F T} {a : ℂ}

theorem HookFrame.StressIdentity.mixed (h : F.StressIdentity T a) (b i : Fin 2) (z : WeylPair) :
    F.pair b i z = a • stressEval T i b z + (3/2:ℂ) • F.p b z (F.j i z) -
      (1/2:ℂ) • F.p i z (F.j b z) := by
  linear_combination (norm := module)
    (1/2:ℂ) • h b i z + (1/2:ℂ) • F.polar_skew z b i

theorem HookFrame.p_commute (F : HookFrame V) (i k : Fin 2) (z : WeylPair) (v : V) :
    F.p i z (F.p k z v) = F.p k z (F.p i z v) := by
  simp only [HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  rw [F.partials i 0 k 0,F.partials i 0 k 1,F.partials i 1 k 0,F.partials i 1 k 1]
  module

theorem HookFrame.Qp (F : HookFrame V) (b i : Fin 2) (z : WeylPair) (v : V) :
    F.Q b (F.p i z v) = F.p i z (F.Q b v) := by
  simp only [HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,F.commute]

theorem HookFrame.StressIdentity.variation (h : F.StressIdentity T a) (b : Fin 2) (z : WeylPair) :
    F.Q b (F.currentCurl z) =
      a • (F.p 0 z (stressEval T 1 b z) - F.p 1 z (stressEval T 0 b z)) +
      (3/2:ℂ) • (F.p b z (F.p 0 z (F.j 1 z)) - F.p b z (F.p 1 z (F.j 0 z))) := by
  rw [HookFrame.currentCurl,map_sub,F.Qp,F.Qp]
  change F.p 0 z (F.pair b 1 z) - F.p 1 z (F.pair b 0 z) = _
  rw [h.mixed,h.mixed]
  simp only [map_add,map_sub,map_smul]
  rw [F.p_commute 0 b,F.p_commute 1 b,F.p_commute 0 1]
  module

#print axioms XuGap.HookFrame.StressIdentity.mixed
#print axioms XuGap.HookFrame.p_commute
#print axioms XuGap.HookFrame.Qp
#print axioms XuGap.HookFrame.StressIdentity.variation

end XuGap
