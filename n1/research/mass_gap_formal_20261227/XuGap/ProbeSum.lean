import XuGap.ProbeWard

/-!
# Linear combinations of separated probes

A sum only has to represent the combined pair for all sufficiently
small radii. The threshold can depend on both probes.
-/
noncomputable section
open Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {L : I → ℝ → SpherePair V} {q r p D : Module.End ℂ V}

structure ProbeSum (P₀ : Separated I V) (L : I → ℝ → SpherePair V) where
  mix : ℂ → ℂ → I → I → I
  one : ∀ a b i k v, P₀.eval (mix a b i k) v = a • P₀.eval i v + b • P₀.eval k v
  pair : ∀ a b i k, ∀ᶠ t in atTop, ∀ v w,
    L (mix a b i k) t v w = a • L i t v w + b • L k t v w

variable (N : ProbeSum P₀ L)

def ProbeSum.combine (Q : ProbeTransfer P₀ L q p) (R : ProbeTransfer P₀ L r p) (a b : ℂ) :
    ProbeTransfer P₀ L (a • q + b • r) p where
  move i := N.mix a b (Q.move i) (R.move i)
  one i v := by
    simp only [N.one,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,Q.one,R.one]
  pair i := by
    filter_upwards [N.pair a b (Q.move i) (R.move i),Q.pair i,R.pair i] with t h q₀ r₀
    intro v w
    simp only [h,q₀,r₀,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add]
    module

def ProbeSum.spin {Q : Fin 2 → Module.End ℂ V} (M : ∀ i, ProbeTransfer P₀ L (Q i) p)
    (d : WeylPair) : ProbeTransfer P₀ L (spinEval d Q) p :=
  N.combine (M 0) (M 1) (d 0) (d 1)

theorem ProbeSum.spin_one {Q : Fin 2 → Module.End ℂ V}
    (M : ∀ i, ProbeTransfer P₀ L (Q i) p) (d : WeylPair) (i : I) (v : V) :
    P₀.eval i (spinEval d Q v) = P₀.eval ((N.spin M d).move i) v :=
  (N.spin M d).one i v

#print axioms XuGap.ProbeSum.spin_one

end XuGap
