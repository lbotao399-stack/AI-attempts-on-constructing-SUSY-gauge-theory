import XuGap.TensorRate
import XuGap.SlotAngularMomentum

/-!
# Algebraic direct sum of finite spin multiplets

The copy index is arbitrary. Each vector has finite support in the
whole basis. Arbitrary multiplicity at a given pair of spins is allowed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure SpinLayout where
  copy : Type
  undotted : copy → ℕ
  dotted : copy → ℕ
  odd : copy → Bool

abbrev SpinLayout.places (L : SpinLayout) (k : L.copy) :=
  Fin (L.undotted k + 1) × Fin (L.dotted k + 1)

abbrev SpinLayout.indices (L : SpinLayout) := Σ k, L.places k

structure TensorBasis (V : Type) [AddCommGroup V] [Module ℂ V] where
  L : SpinLayout
  basis : Basis L.indices ℂ V

variable (B₀ : TensorBasis V)

abbrev TensorBasis.space (k : B₀.L.copy) := BiSpin (B₀.L.undotted k) (B₀.L.dotted k)

def TensorBasis.inject (k : B₀.L.copy) : B₀.space k →ₗ[ℂ] V :=
  (Pi.basisFun ℂ (B₀.L.places k)).constr ℂ fun i => B₀.basis ⟨k,i⟩

theorem TensorBasis.inject_unit (k : B₀.L.copy) (i : B₀.L.places k) :
    B₀.inject k (Pi.basisFun ℂ _ i) = B₀.basis ⟨k,i⟩ :=
  Basis.constr_basis _ _ _ _

theorem TensorBasis.decompose (v : V) :
    (∑ i ∈ (B₀.basis.repr v).support, (B₀.basis.repr v) i • B₀.basis i) = v :=
  B₀.basis.linearCombination_repr v

theorem TensorBasis.ext {U : Type} [AddCommGroup U] [Module ℂ U] {f g : V →ₗ[ℂ] U}
    (h : ∀ k x, f (B₀.inject k x) = g (B₀.inject k x)) : f = g := by
  apply B₀.basis.ext
  rintro ⟨k,i⟩
  rw [← B₀.inject_unit]
  exact h _ _

def TensorBasis.lift (A : ∀ k, Module.End ℂ (B₀.space k)) : Module.End ℂ V :=
  B₀.basis.constr ℂ fun i => B₀.inject i.1 (A i.1 (Pi.basisFun ℂ _ i.2))

theorem TensorBasis.lift_inject (A : ∀ k, Module.End ℂ (B₀.space k))
    (k : B₀.L.copy) (x : B₀.space k) :
    B₀.lift A (B₀.inject k x) = B₀.inject k (A k x) := by
  suffices (B₀.lift A).comp (B₀.inject k) = (B₀.inject k).comp (A k) from
    LinearMap.congr_fun this x
  apply (Pi.basisFun ℂ (B₀.L.places k)).ext
  intro i
  rw [LinearMap.comp_apply,B₀.inject_unit,lift,Basis.constr_basis]
  rfl

#print axioms XuGap.TensorBasis.inject_unit
#print axioms XuGap.TensorBasis.decompose
#print axioms XuGap.TensorBasis.ext
#print axioms XuGap.TensorBasis.lift_inject

end XuGap
