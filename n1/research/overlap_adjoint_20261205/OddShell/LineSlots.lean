import OddShell.PairLift
import XuGap.TensorBasis
import XuGap.HookFrame

/-! Polynomial identities for every component of the charge, axial current and symmetric spin powers. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem fieldPolynomial.column {x : ℂ → WeylPair}
    (h : ∀ i, linePolynomial fun z => x z i) (D : Fin 2 → ℂ → V)
    (p : ∀ i, fieldPolynomial (D i)) :
    fieldPolynomial fun z => spinEval (x z) (fun i => D i z) :=
  ((p 0).scale (h 0)).add ((p 1).scale (h 1))

theorem fieldPolynomial.charge {x : ℂ → WeylPair}
    (h : ∀ i, linePolynomial fun z => x z i) (A : Fin 2 → Module.End ℂ V)
    {v : ℂ → V} (p : fieldPolynomial v) :
    fieldPolynomial fun z => spinEval (x z) A (v z) := by
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply]
  exact ((p.map (A 0)).scale (h 0)).add ((p.map (A 1)).scale (h 1))

theorem fieldPolynomial.basis {I : Type} [Fintype I]
    (L : (I → ℂ) →ₗ[ℂ] V) {v : ℂ → I → ℂ}
    (p : ∀ i, linePolynomial (fun z => v z i)) :
    fieldPolynomial (fun z => L (v z)) := by
  let b := Pi.basisFun ℂ I
  intro k
  have h : (fun z => k (L (v z))) = fun z => ∑ i, v z i * k (L (b i)) := by
    funext z
    have e := congrArg (k.comp L) (b.sum_repr (v z))
    simp only [map_sum,LinearMap.comp_apply,map_smul,smul_eq_mul,b,Pi.basisFun_repr] at e
    exact e.symm
  rw [h]
  exact linePolynomial.sum Finset.univ (fun i z => v z i * k (L (b i)))
    (fun i => (p i).mul (linePolynomial.constant _))

theorem fieldPolynomial.pure {x y : ℂ → WeylPair}
    (h : ∀ i, linePolynomial fun z => x z i)
    (k : ∀ i, linePolynomial fun z => y z i)
    (m n : ℕ) (L : BiSpin m n →ₗ[ℂ] V) :
    fieldPolynomial fun z => L (spinPairPower m n (x z) (y z)) := by
  apply fieldPolynomial.basis
  intro i
  exact (((h 0).pow (m-i.1.val)).mul ((h 1).pow i.1.val)).mul
    (((k 0).pow (n-i.2.val)).mul ((k 1).pow i.2.val))

theorem fieldPolynomial.dotted {y : ℂ → WeylPair}
    (k : ∀ i, linePolynomial fun z => y z i)
    (n : ℕ) (L : SpinSlots 1 (n+1) →ₗ[ℂ] V) :
    fieldPolynomial fun z => L (dottedMonomial n (y z)) := by
  apply fieldPolynomial.basis
  intro i
  exact ((k 0).pow (n-i.2.val)).mul ((k 1).pow i.2.val)

#print axioms XuGap.NativeSchwartz.fieldPolynomial.column
#print axioms XuGap.NativeSchwartz.fieldPolynomial.charge
#print axioms XuGap.NativeSchwartz.fieldPolynomial.basis
#print axioms XuGap.NativeSchwartz.fieldPolynomial.pure
#print axioms XuGap.NativeSchwartz.fieldPolynomial.dotted
end XuGap.NativeSchwartz
